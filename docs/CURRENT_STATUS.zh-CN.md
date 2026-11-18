# 当前工作入口（2026-11-18）

当前为原1–11规划的第10阶段；第11阶段未开始。阶段表见[AGENT_WORKFLOW](AGENT_WORKFLOW.zh-CN.md)，对象规格见[OBJECT_TARGET](OBJECT_TARGET.zh-CN.md)。历史逐批验收保存在Git和不可改写的验收报告；旧报告中的待办不代表当前缺口。

最终目标仍是纯集合语言／普通nativeZF中原推导核的 `FirstOrder.Derives nativeZF [] InternalConsistency.goal`。`goal`准确为 `nativeCon false → nativeCon true`，目标理论为ZF+PP+ACwo+¬AC；Con覆盖全部内部／非标准ω证明码、完整公理测试及原六规则Root。最终主句与reduction尚未证明，`closing_kernel_certificate`只证明`reduction → goal`。

## 最新实际验收

第 25 模式的存在分支已实现见证子式的对象层传输。在原见证条件下，两边的实际重绑定查询都还原成直接子式查询，两张名字表用同一见证名字扩展后交给子式归纳。成员和顺序查询在同一对条件及自由参数表上对齐，名字域查询复用同一名字的规范查询。三项守卫和实际子式 Root 已接入原存在引入，重建另一张表上的实际尾式。原见证的成员与顺序 Root，以及另一侧尾式及其反证，已沿原自由变量开式提举到同一名字作用域。只要在该作用域得到那条实际尾式的 Root，原反证与两次见证消去就能推出上层尾式。两侧名字表已沿原开式的同一索引映射提举两次。原项重命名唯一性与内部 cons 单射性对齐两侧条件头及所选运行记录中的左名字表，逐位置配对也已传到参与实际查询的两张表。生成等式的 Root 已沿条件加强和名字开式传到同一见证，其两端与实际名字表中的配对项经原重命名唯一性对齐。利用严格子式的归纳假设及原来的条件、次序、定义域守卫重建了右侧存在尾项。外层父式已从右侧的实际开式导出。复用 `ForcingExistTailComparison.from_queries`核对同一尾项在旧列与所选条件列的实际输出，再用原全称规则闭合。存在构造步仍以严格子式传输为前提。原子构造步从现成的运行记录取得预序 Root，经实际槽位覆写将它用于选中列的查询，并复用等词自反性和原子同余在生成等式自己的绑定表上导出对称式。对象同余归纳谓词现量化实际运行记录、两张名字表和查询。原子按实际编译输出处理，合取、否定和存在使用原编译记录，从严格子码取得归纳假设。第 25 模式还需规范化后的析取、蕴涵、等价和全称构造，以及闭合整段对象归纳并接入原逻辑叶分派。[验收记录](../verification/forcing-existential-witness-congruence-acceptance.json)。

第 25 模式的否定递归步已在原推导核通过验收。它从实际父查询生成更强条件及守卫，用已验收的任意码单调性传输另一张名字表上的否定前提。子式相容性提供同一见证条件上的正查询传输，原反证、蕴含引入和受守卫全称规则闭合实际父查询。子式归纳假设仍待由完整内部公式归纳提供。[验收记录](../verification/forcing-negative-congruence-step-acceptance.json)。

第 25 模式的两侧名字表和指定等式现已能一起传到原开式产生的更强条件。两侧复用开式的实际索引映射和自由参数表，逐位置关系由原核推导。强迫等式先经原证明树重命名进入弱化背景，再沿原条件单调性传输到见证条件。入口给子式归纳提供实际名字表、逐位置关系和新等式 Root。[验收记录](../verification/forcing-paired-opened-condition-acceptance.json)。

第 25 模式的原子成员式与等式已支持同一条件下的双向 Root 传输。逆向从实际对角式和指定等式经原相容性规则构造反向查询 Root，再交换两侧名字表。指定等式也可以沿原运行的条件更新下移，内部构造新查询和推导，并保留两个操作数的名字码。任意内部公式的归纳和原规则分派仍待闭合。[验收记录](../verification/forcing-reversed-equality-condition-acceptance.json)。

第 25 模式已把逐位置名字表关系接到原子式 Root 的正向传输。从左右实际原子查询读取四个名字码，为两个操作数分别构造实际强迫等式查询。名字相同的分支重放对象层反身性，指定替换对的分支重放已有强迫等式 Root。两条等式 Root 接入原成员式和等式相容性证明。入口保留同一运行中的偏序和指定等式 Root 前提。[验收记录](../verification/forcing-paired-atomic-root-acceptance.json)。

第 25 模式的两次实际实例查询现在提供逐位置的名字表关系。在任意内部位置，左右名字码相同，或分别等于原替换等式的两端。此关系通过实际项替换、两侧加入同一个绑定名字，以及使用同一对索引映射的实际重命名。后续需把此关系和强迫等式的 Root 一起用于原公式码归纳。[验收记录](../verification/forcing-equality-name-pairs-acceptance.json)。

第 25 模式的成员式和等式传输已通过原核验收。`ForcingAtomicMonoImages.congruence_from_compiled_queries` 读取同条件下四个实际编译查询，对齐两条等词与两侧原子式的实际操作数，复用源成员相容性、对称性、传递性和原蕴含消去，从两条强迫等词及原原子式的 Root 得到替换后 Root。[验收记录](../verification/forcing-atomic-congruence-acceptance.json)。

第 25 模式的两次实际实例化已通过对象层验收。原检查行的两个 `InstantiateTop` 记录指向同一个公式体。两侧复用第 20、23 模式的有界重命名，并在同一条件下分别将实际实例查询对齐到「实际名字 :: 原尾表」上的同一公式体查询。从强迫等式传输 Root、闭合父查询及接入分派仍待完成。带名字域条件的分派覆盖保持 26/27。[验收记录](../verification/forcing-equality-instantiation-acceptance.json)。

原逻辑第 24 模式 `∀(A→B) → (∃A→B)` 已闭合并接入实际逻辑叶分派。从实际负后件开式取得所选条件，沿已有单调性接口传输两项正前件，在同一条件消去原存在见证和外层负见证。两次原蕴含引入得到实际父查询的 Root。逻辑叶覆盖 26/27。[整仓验收记录](../verification/forcing-exists-elimination-acceptance.json)。

第 24 模式已经复用第 21 模式的条件和名字传输。全称前件和负后件通过同一原开式抵达实际存在见证。从同一名字的域守卫和正体推出 B，再与负后件得出假式。`refute_exists_elimination_with_pair` 将这个反证用于消去实际存在查询的两层见证，返回局部背景下的假式 Root。固定 Lean 4.33.1 在 WSL 2 的整仓验收通过，原有依赖逐项不变，新增私有证明的依赖与既有量词证书相同。[验收记录](../verification/forcing-exists-elimination-witness-discharge-acceptance.json)。

第 24 模式的实际检查行、量词编译和同名后件推导已验收。全称前件与存在式共用同一份 A 编译，B 的弱化与抽象沿现有原核定理对齐。exists_elimination_at_opened_name 将原存在式开式中的 A 查询对齐到实际名字表，在同一条件实例化全称并推出旧作用域中的 B。refute_existential_query_at_runtime 从实际存在查询生成两层见证，并用给定的局部反证消去它们。整仓九项命令通过，40394 项原有依赖逐项相同，0 警告。四个端点另通过依赖审计。[本批验收报告](../verification/forcing-exists-elimination-opened-name-acceptance.json)。


2026-11-18：固定 Lean 4.33.1 在 WSL 2／Ubuntu 24.04 中完成本批 3380 项构建、9 条验收命令（含 5 条 `--trust=0`）和 40394 项声明审计，零警告；全部原有依赖逐项不变。四项新增私有证明及实际证明树分支另以 `--trust=0` 审计，依赖集合与既有量词证书相同；121 个公共定理的源码签名相同；剩余逻辑叶回调减少第 21 模式这一项义务。[本批验收报告](../verification/forcing-forall-distribution-acceptance.json)。Linux 验证目录是 Windows 源码镜像，不声称是独立干净 Git 检出；Windows 安全设置未改动。

固定源 `forceFormula_all` 的任意合法名字正向现已闭合内部 Root 构造：从实际量词体运行生成原 `exists_force_neg` 反例，复用绑定列重定基、准确升域首项／继承尾表、名字域升域和条件单调性，把同一全称前件及域证明传到反例条件；调用已有同名反证，再以原 `force_from_opened_witness_refutation` 消去反例。入口 `universal_body_at_named_query` 消费实际全称编译记录，不要求名字来自旧参数索引，不假定所需负体反例或正体结论。

第 21 模式 ∀(A→B) → (∀A→∀B) 已接入实际逻辑叶分派。证明构造两前件的实际合取查询，沿原全称反例的条件和名字开式传输，在反例位置恢复两个全称前件及原 Dom 守卫。refute_forall_distribution_at_name 消费同名 B Root 并对齐原负体查询，forall_distribution_close_at_diagonal 消去原两层反例，既有嵌套蕴含接口闭合原父查询。消费者为 logical_root_at_query_using 和原 forcing_logical_induction_branch_using。剩余回调现排除第 21 模式。

第 25 模式的两侧名字表和实例查询已对齐，成员式与等式的实际查询传输已验收。仍需沿原 `forceFormula_tuple_congr` 把同条件传输推广到任意内部公式码，在否定和量词分支处理下移条件及扩展名字表，然后闭合父查询并接入分派。

逻辑模式 25、理论公理叶、完整证明树闭合、实际根背景消去及最终 reduction／Con 主句仍待完成。完整 ZF 模式与 L/ZFC 解释已有原核证书。

统一证明树的名字域不变量仍携带同一背景中的可用名字见证及实际名字表合法性。缩域、全称、替换的接线已验收。`forcing_concrete_empty_runtime_kernel_certificate` 从不含该见证的输入构造扩充 Extra 的运行并保留旧名字表；它不等于消去了实际根的背景。此前验收见[名字域不变量报告](../verification/forcing-name-availability-invariant-acceptance.json)及[量词编译报告](../verification/forcing-forall-distribution-compilers-acceptance.json)。

具体缩域证书 `forcing_concrete_strengthening_kernel_certificate` 采用与原目标公理证明相同的 40 槽 `ForcingConcreteSystem.Core`、实际偏序及 HS 域。从 Core 已有的乘积作用、滤子顶元和第 1 槽空集推出所选名字的 Dom，通过同表替换把对象推导接到实际缩域节点。具体缩域入口要求同一条件自由参数表上的 Core 与空名等式的替换输出为实际运行的 Extra。所需 Root 由现有布局投影生成。该固定运行入口保留替换记录前提。 本批 3380 项整仓构建、9 条验收命令、75 项源码锁及 16 项兼容性和 Comparator 防护测试均通过。40393 项公理审计结果与上一批逐项一致，零警告。

原缩域的空名字证书 `forcing_strengthening_empty_name_kernel_certificate` 复用既有 `ForcingHS.empty_kernel_certificate`。它在同一条件自由参数表上实例化行动族、群属于滤子和空名三个前提，使用已有对象层 Root 推出原 Dom Root，并以该名字闭合实际缩域节点。两种原公理测试均适用。这是通用入口的输入。 本地完整验收通过 3380 项构建、9 条验收命令、75 项源码锁、16 项兼容性及 Comparator 防护测试。公理审计共 40392 项，零警告，原有 40391 项依赖逐项一致。

原缩域节点已接入带名字域条件的归纳。通用原核证书 `forcing_strengthening_proof_induction_kernel_certificate` 的 `withNames := true` 实例，在实际运行记录中消去合法填充名字的对象存在式，复用已有 cons 名字表和编译弱化定理，从较小证明码的 Root 闭合父查询。该通用归纳入口保留对象存在式前提。本批通过 Windows 整仓构建 3380 项、9 条验收命令、16 项兼容性和 Comparator 防护测试。40391 项已审计声明的依赖与基线逐项一致。

原全称概括已接入带名字域条件的证明树归纳。原反例的两个内层开式逐次传输继承名字，剥离条件列后得到实际前驱尾表。新名字由同一开式的 Dom 守卫证明合法，再与尾表组合并用于较小证明码归纳。该分支消去原反例并闭合父 Root，对应 `forcing_forall_proof_induction_kernel_certificate` 的 `withNames := true` 实例，适用于两种原公理测试。本批 Windows 整仓构建 3380 项、9 条验收命令、16 项兼容性和 Comparator 防护测试均通过，40391 项已审计声明的公理依赖逐项一致。

逻辑公理叶已从原检查表读出实际逻辑查询和全部 27 个规范化分支。第 7 模式 ⊤ 复用原常元编译，第 8 模式 ⊥ → φ 复用 OpenAI 原强迫蕴含引入和原 Hilbert 爆炸律，覆盖任意内部后件码。两项均在实际父运行和查询上生成 ZF Root。普通 nativeZF 原核证书为 ForcingSourceDensity.forcing_logical_truth_and_explosion_kernel_certificate。第 1、2 模式 A → (A → A) 与 A → (B → A) 复用两次原强迫蕴含引入，在所选条件用对象单例携带外层前件。普通 nativeZF 原核证书为 ForcingSourceDensity.forcing_logical_weakening_kernel_certificate。第 12、13 模式 A∧B → A 与 A∧B → B 复用原强迫蕴含引入。实际合取编译经同表替换分解，所选子查询与父节点要求的后件查询由原唯一性定理对齐。原核证书为 ForcingSourceDensity.forcing_logical_conjunction_projection_kernel_certificate。第 11 模式 A → (B → A∧B) 复用同一嵌套蕴含回放，分别从内部单例前提和内层新前件读取同表的两个实际子查询，并以原合取规则生成 Root。原核证书为 ForcingSourceDensity.forcing_logical_conjunction_introduction_kernel_certificate。第 3、5、10 模式复用两层原蕴含引入，在有效所选条件下对同表的 A 和 ¬A 查询应用原自反反证，再由原假式消去得到任意实际后件。原核证书为 ForcingSourceDensity.forcing_logical_contradiction_kernel_certificate。第 17–19 模式消费双条件编译记录的两个蕴含分量。原编译唯一性对齐两份独立蕴含编译，再复用同表合取构造、投影和原蕴含引入。原核证书为 ForcingSourceDensity.forcing_logical_biconditional_kernel_certificate。第 14、15 模式消费实际析取编译记录，并由原编译唯一性证明它与对象式 ¬A → B 有同一编译输出。左引入复用同条件反证，右引入复用单例前件传递，外层蕴含保留实际原析取后件。原核证书为 ForcingSourceDensity.forcing_logical_disjunction_introduction_kernel_certificate。第 0 模式跨三层原蕴含引入传递实际前件，使用对象配对承载 A→B 与 A→(B→C)，再在同一所选条件和替换表上用三次原 MP 得到 C。原核证书为 ForcingSourceDensity.forcing_logical_implication_distribution_kernel_certificate。第 26 模式从原逻辑节点和实际父查询读取重复项，在共同替换表中对齐两处项码，并将原强迫相等反身性重放为实际父查询的 Root。原核证书为 ForcingSourceDensity.forcing_logical_reflexivity_kernel_certificate。第 9 模式 `(A → ⊥) → ¬A` 从原逻辑节点读取两侧实际编译。原蕴含引入将前件带到有效的所选条件，再从实际否定开式的同一新鲜条件读取三份查询，以原 MP 闭合否定尾式。原核证书为 ForcingSourceDensity.forcing_logical_negation_kernel_certificate。第 4 模式 `(¬A → A) → A` 复用原古典分支的反强迫开式。从反例条件得到实际 ¬A 查询及其 Root，再实例化同一条件上的 ¬A → A，排除反例并闭合实际父查询。原核证书为 ForcingSourceDensity.forcing_logical_classical_kernel_certificate。第 6 模式 `(A → B) → ((¬A → B) → B)` 复用原反强迫见证。在同一反例条件上传输 A → B，从实际 ¬B 和原核逆否取得 ¬A，再以实际 ¬A → B 排除反例。两层原蕴含引入闭合实际父查询，证书为 ForcingSourceDensity.forcing_logical_case_split_kernel_certificate。第 16 模式消费原析取编译与 `¬A → B` 的同输出等价，在同一所选条件上与实际 `B → C` 合成 `¬A → C`，随后复用第 6 模式的反例闭合及实际 `A → C` 得到 `C`。三层原蕴含引入闭合实际父查询，证书为 ForcingSourceDensity.forcing_logical_disjunction_elimination_kernel_certificate。第 22 模式 `A → ∀ A` 从原逻辑节点读取实际前件和全称码。复用已有弱化—抽象抵消、强迫单调性、参数表覆写和尾表一致性，把前件 Root 传到原反例的内层条件和实际名字。与同一运行中的否定体闭合假式 Root，消去原反例，并以原蕴含引入闭合父查询。原核证书为 ForcingSourceDensity.forcing_logical_vacuous_forall_kernel_certificate。只需运行记录的逻辑叶分支已接入二十三项。第 20、23 模式已从原检查行读出实际实例化和参数索引，并构造首位取参数、其余位置取原索引的内部重命名图。原实例化后重化与直接混合替换的输出由已有对象公式抵消归纳对齐。量词体先提升再按实际参数重命名也给出同一个重化公式码。两条原检查行现已用全码编译重命名定理对齐量词体与实例的实际强迫编译码，并保留实际参数索引及图。在同一条件下，量词体在「实际选中名字 :: 原参数表」上的查询与实例在原参数表上的查询已经对齐，且实例 Root 可传到体查询。原 OpenAI 规则的参数类型约束已写成内部名字域条件，已证明空参数表满足该条件，原替换复合与支持缩小保持该条件，并可用实际名字域 Root 把条件扩展到首项加入后的参数表。已在同一实际查表实参上生成原 Dom 查询及其 Root，并在同一原核接口中返回量词体与实例的查询等式，供第 20、23 模式分别向两个方向传输 Root。第 23 模式现可用实际条件与名字生成原存在尾式的两层代入查询，复用原量词实例化及合取原核证明，从四条实际叶 Root 闭合尾式。已在同一自反条件下用原共同背景投影与预序行生成实际成员和顺序 Root，并把同一参数表上的实例 Root 传到实际重绑定体查询。原 Dom 守卫查询已用同一实际名字和基参数表与规范 Dom 查询证明相等，第四条 Root 已接入。第 23 模式的原 exI 子推导已在满足名字域条件的任意实际赋值上闭合。从实例的实际索引取名字，把实例 Root 经原强迫单调性传到任意所选条件，并用同一名字和所选条件的自反性闭合存在尾式及外层全称。尾式保留原外层条件列，重绑定的体查询使用所选条件列。实际父蕴含现已闭合，原核证书为 `ForcingSourceDensity.forcing_logical_existential_instantiation_kernel_certificate`，其对象前提包含源名字域条件。第 20、23 模式已接入原逻辑叶分派的名字域分支。连同第 21、24 模式，共覆盖 27 个模式中的 26 个。MP 在同一运行记录上将名字域条件传给两个实际前驱。原替换节点复用原映射和复合图证明前驱名字表满足同一域条件，随后实例化较小码归纳假设。两项均有 nativeZF 原核闭句。第 20 模式从原逻辑节点的实际父蕴含读取全称和实例两侧，打开原全称编译的否定—存在—否定记录。使用同一个实际参数的查表名字和原提升映射，已在对象层对齐全称体的负查询与实例的负查询，并生成同一名字的域 Root。原核证书为 `ForcingSourceDensity.forcing_logical_universal_instantiation_argument_kernel_certificate`。该证书现同时给出同一所选运行记录内的反证：用原否定源码编译和原存在引入把负实例 Root 变为 `∃¬` 的 Root，再与原全称外层否定合成假式 Root。实际父蕴含已从原负合取开式投影同点的全称与负实例 Root，在同一新鲜条件提升所选名字及其域 Root，调用同条件反证并以原守卫封闭父 Root。完整原核证书为 `ForcingSourceDensity.forcing_logical_universal_instantiation_kernel_certificate`。缩域仍需用具体 HS 解释的空名字解除合法填充前提，完成逻辑模式 25、理论公理叶及最终归约。

原替换节点已接入统一的对象证明树归纳。实际 mode 3 参数映射同时连接前驱重编码与父重编码，以及独立作用域下的两份强迫编译。将该映射与父名字表复合后，两份实际求值查询在同一条件和自由参数表下得到同一个码，从较小码归纳的前驱 Root 回传父 Root。普通 `nativeZF` 原核证书为 `ForcingSourceDensity.forcing_substitution_proof_induction_kernel_certificate`，适用于两种原公理测试。

原全称引入 `allI` 已接入统一的对象证明树归纳。`ForcingSourceDensity.forcing_forall_proof_induction_kernel_certificate` 在普通 `nativeZF` 原核中，从原公理测试的接受节点和较小证明码归纳推出父节点的强迫性质。证明在实际反例条件和名字下比较负子式的原打开查询与直接替换，按原四种变量规则和全内部公式归纳对齐，并与实际前驱 Root 导出假式。随后按原量词规则消去两层见证，恢复原父查询的 Root。

原 `forceFormula_all` 反向已从实际父运行记录和全称规范化内部生成外层反例开式。普通 `nativeZF` 证书读取 `Neg(Ex(Neg X))` 的三个真实编译，复用父条件的原预序和守卫，在同一选定 `q` 上生成存在查询、实际否定尾式及嵌套存在式的反身 Root，保留两层绑定的作用域和替换字段。[整仓验收](../verification/forcing-forall-counterexample-runtime-acceptance.json)

原全称节点的实际重编码现已在普通 `nativeZF` 中证明以真实前驱的重编码为量词体。由原父编译图和子编译唯一性，已取得以真实前驱编译码为输入的父公式完整全称规范化。[整仓验收](../verification/forcing-forall-reification-acceptance.json)

原全称概括节点已在普通 `nativeZF` 中读出实际父全称码、抽象矩阵和真实前驱。任取同一参数作用域内合法的名字项，复用运行记录扩展名字表，从较小码归纳取得真实前驱查询及其 Root。[整仓验收](../verification/forcing-forall-predecessor-acceptance.json)

原证明树的缩域分支已在普通 `nativeZF` 原核闭合。证书消费原检查表、存在量化的真实节点载荷和较小证明码归纳假设，在同一条件与参数表对齐实际编译及代入记录，取得原父查询的 Root。适用于原 ZF/U 两种公理测试。[整仓验收](../verification/forcing-strengthening-induction-acceptance.json)

实际强迫编译的有界重命名已通过内部有界归纳覆盖全部十一类公式构造，取得普通 `nativeZF` 原核闭句 `ForcingSourceDensity.compiler_rename_kernel_certificate`。证明从两份父编译记录读取真实子编译与子重命名，量词分支在提升后的作用域应用归纳假设。该证书已被缩域分支消费。[整仓验收](../verification/compiler-rename-induction-acceptance.json)

存在和全称的实际递归编译已在普通 `nativeZF` 原核中证明保持有界重命名，前提是实际子编译输出满足该关系。存在使用五项实际守卫、子编译和八个原构造，全称沿用原否定—存在—否定规范化。后两次图提升在同一组见证上内部生成。[整仓验收](../verification/quantified-compiler-rename-acceptance.json)

存在子编译的两次实际运行现已在普通 `nativeZF` 原核中证明保持有界重命名。证明读取两份完整的十二见证记录，覆盖新绑定名字、旧有界名字、被选自由条件及其余自由项。条件重绑定与存在子编译共用实际替换表推送和内部公式比较。该定理已被上述存在分支消费。[整仓验收](../verification/exist-child-rename-acceptance.json)

否定、合取、析取、蕴含和双条件的实际递归强迫编译现已在普通 `nativeZF` 原核中证明保持有界重命名。否定消费两次原重绑定、成员与顺序守卫和实际外层构造。析取、蕴含与双条件按各自原规范化记录复用否定与合取。[整仓验收](../verification/boolean-compiler-rename-acceptance.json)

原条件重绑定在普通 `nativeZF` 原核中证明与有界重命名交换。输入为同一个自由参数恒等码、原映射及其真实提升、两个完整原重绑定记录。证明直接生成真实图及替换见证，经已有内部公式消去覆盖任意合法内部码。该定理已被上述否定分支消费。[整仓验收](../verification/rebind-rename-acceptance.json)

实际强迫编译的真、假、成员、相等四个原子分支已在对象层证明保持有界重命名。成员与相等从原重命名记录获得实际项像，再消费真实编译模板的两个项槽和恒等自由参数表。该证书覆盖任意内部合法原子码。[整仓验收](../verification/atomic-compiler-rename-acceptance.json)

若两个编译输出满足原有界重命名关系，扩展名字表与同一参数表的实际替换查询在原核中证明为同一个码，并将子查询的 Root 传回父查询。证明使用原 cons 尾字段定律和全内部公式取消，覆盖任意合法内部码。缩域分支仍须从实际强迫编译推导该重命名关系。[整仓验收](../verification/strengthening-shifted-query-acceptance.json)

缩域规则的父子重编码已在原核对齐。对任意合法内部公式码，真实子重编码等于用原位移码对真实父重编码执行有界变量重命名所得的码，重命名证书和实际映射在对象层构造。强迫编译在四类原子码上已保持该重命名。[整仓验收](../verification/weakening-reification-commutes-acceptance.json)

原自由变量弱化后，真实子节点的重编码现可在对象层直接从父源码生成。它使用原程序的同一个位移码，把自由变量 `i` 映到有界变量 `i+1`，复用内部公式取消定理覆盖所有合法内部码。该替换已由上面的父子重编码对应消费。[整仓验收](../verification/weakening-reification-acceptance.json)

缩域规则已从原六规则的检查表和较小证明码归纳取得真实前驱。对象推导生成子节点的扩展名字表、重编码、强迫编译及替换查询，并从实际子归纳假设取得共同条件和背景下的 Root。父子查询的传输还未闭合。[整仓验收](../verification/strengthening-child-query-acceptance.json)

原六规则归纳现已消费实际 MP 分支。统一二元对象性质量化所有有效的共同条件运行记录。原较小证明码归纳从实际节点取得两个真实前驱的性质，MP 矩阵在同一任意运行记录上实例化两者并证明父节点的统一性质。已取得适用于原 ZF/U 两种理论测试的普通 `nativeZF` 原核闭句。[整仓验收](../verification/forcing-mp-proof-induction-acceptance.json)

原六规则的 MP 分支已接入实际证明树节点。对象证明从原局部检查表选出与节点标签一致的 MP 分支，再对齐作用域、结论和两个真实前驱。它从前驱字段生成重编码、编译及实际强迫查询，在同一条件消费两个归纳假设，得到任意实际父查询的证明码。已取得普通 `nativeZF` 原核闭句。[整仓验收](../verification/forcing-mp-tree-acceptance.json)

OpenAI `forcing_sound.impI` 的后件对象归纳假设现在只要求在有效的所选运行记录上成立，并显式使用局部背景到该记录共同背景的 Root。两项输入均由原蕴涵的实际编译和共同运行记录在对象层生成；任意内部前提集按原单调性传输，再加入精确前件并返回原条件下实际蕴涵的 Root。新接口已取得普通 `nativeZF` 原核闭句。[整仓验收](../verification/forcing-impi-valid-runtime-acceptance.json)

OpenAI `forcing_sound.impE` 已在对象层回放。入口消费实际源蕴含构造及三个实际编译记录，在同一条件及自由表上生成运行记录，以原预序和成员 Root 证明自反守卫，应用既有正向强迫蕴含并返回原背景下的后件 Root。已取得普通 `nativeZF` 的闭句。[整仓验收](../verification/forcing-mp-acceptance.json)

OpenAI `forceFormula_imp` 反向已从共用运行记录及实际编译记录回放。内部生成归一化否定的新鲜开式、所选条件表和三个实际子式查询。继承预序和父条件成员证明取自已有布局，所选条件预序行与实际守卫对齐；右侧全称 Root 在同一新鲜条件上生成点态蕴含并闭合原反向推导。[整仓验收](../verification/force-implication-reverse-runtime-acceptance.json)

OpenAI `forceFormula_imp` 正向已闭合。从共同运行记录及原编译、替换和 Root 输入内部生成密度、否定和假码。实际前件查询在同一绑定列上生成，先提升 `q` 处的 Root，再复用原全码单调性传到实际反强迫见证 `r`。该前件与两个实际守卫共同进入原反证。已取得普通 `nativeZF` 的原核闭句，并由上述强迫 MP 消费。[整仓验收](../verification/force-implication-forward-acceptance.json)

从原蕴含编译、父式 Root 和共同底表上的实际条件更新，在反强迫见证处生成原蕴含开式。后件否定与反强迫见证使用同一编译结果，成员与顺序的查询保留在同一前缀表，并已在 `nativeZF` 原核给出开式和 Root 的存在证书。[整仓验收](../verification/forcing-implication-update-acceptance.json)

原 `forceFormula_imp` 正向已接通实际反强迫见证开式。从见证体提取反强迫分量，与传到同一条件的前件在同一表上构成原规范化合取。原蕴含开式推出矛盾，消去见证存在式和非强迫假设后，在 `nativeZF` 原核得到该点的后件。入口消费原蕴含开式、两项守卫证明和同点前件，仍须从共同运行记录装配。[整仓验收](../verification/forcing-implication-opened-witness-acceptance.json)

已从共同强迫运行记录、合法源公式码及实际编译和替换记录，构造原 `exists_force_neg` 的密度与否定编译、实际密度开式及所选条件的自由表更新。已取得原推导的 Root 证明码及 nativeZF 原核闭句。下一步接入原 `forceFormula_imp`。[整仓验收](../verification/forcing-exists-force-neg-runtime-acceptance.json)

原 `exists_force_neg` 的反证已在实际密度开式上闭合。原 Hilbert 规则消去局部双重否定并全称化；已有密度到强迫的 Root 与非强迫前提推出假，从而生成原存在式及其 Root 蕴含证明。本端点内部构造所选条件替换和反强迫存在开式。入口仍消费实际密度开式、原自由表更新记录及密度到强迫的 Root，下一步从完整共同运行记录装配这些输入。[整仓验收](../verification/forcing-exists-force-neg-condition-acceptance.json)

原 `exists_force_neg` 的外层拒绝现已通过真实开式，转为对同一 `q` 处否定强迫合取项的 Root 拒绝。拒绝该处密度尾式则由已有的原否定全称证明推出同一个合取项。两个 Root 证明在共同背景中推出假，消去临时拒绝后得到密度尾式的双重否定。`counterexample_double_negation_kernel_certificate` 已回放到 nativeZF。仍需在原证明树内消去双重否定并全称化。[整仓验收](../verification/forcing-counterexample-rejection-acceptance.json)

原 `exists_force_neg` 的外层反强迫存在式现已从原密度守卫和否定编译生成，并在密度全称式打开的同一个新鲜 `q` 上取得实际实例。两个开式的成员和顺序查询码已经在对象层证明相等。`counterexample_opening_kernel_certificate` 给出 nativeZF 原核证书。接下来用该实例闭合外层经典反证并推出原存在结论。[整仓验收](../verification/forcing-counterexample-opening-acceptance.json)

原 `exists_force_neg` 的局部反证现在从原密度壳和旧查询选择同一新鲜条件，执行所选 `q` 的实际自由表更新，再用原否定编译生成另一侧开式。`rejected_density_runtime_kernel_certificate` 在 nativeZF 原核中生成这些记录并导出否定强迫全称式。外层 `q` 的存在见证与经典反证闭合仍待完成。[整仓验收](../verification/forcing-rejected-density-runtime-acceptance.json)

原 `exists_force_neg` 的内层反证已从配对的实际开式推出三项字段等式。同一条件 `r` 的成员守卫读取同一载体字段，顺序守卫归到原关系 `r ≤ q`，强迫查询通过原绑定前缀和条件替换归到同一输入。`paired_density_openings_kernel_certificate` 在普通 nativeZF 原核中从密度尾式的反面导出否定强迫全称式。外层仍需产生配对开式和所选 `q` 更新，构造并闭合反强迫见证。[整仓验收](../verification/forcing-paired-density-openings-acceptance.json)

原 `exists_force_neg` 的内层反证已接到真实开式。`negative_from_density_openings` 消费同一个新鲜条件处的原密度尾式、原否定编译和三项字段等式。它把旧背景下对密度尾式的反证提升到同一开式，再闭合出否定强迫全称式。已有普通 nativeZF 原核证书。三项字段等式仍需从共同运行记录产生，外层反强迫见证仍待闭合。[整仓验收](../verification/forcing-rejected-density-openings-acceptance.json)

OpenAI 原 `exists_force_neg` 所需的密度蕴含已在对象层取得。`ForcingSourceDensity.dense_implies_force` 对实际编译与替换所得的查询生成 `Dense → Force` 的 Root 证明码，使用同一偏序与替换表，并回到原共同背景。`density_implication_kernel_certificate` 给出普通 nativeZF 原核闭句。原定理的反强迫条件见证尚待接入。[整仓验收](../verification/forcing-density-implication-acceptance.json)

OpenAI 原 `force_of_dense` 的完整对象层归纳已闭合。`ForcingSourceDensity.at_code` 在现有共同强迫运行条件下覆盖任意内部合法公式码及其实际编译输出，原编译器中析取、蕴含、双条件及全称式的规范化记录已接入同一归纳。`density_kernel_certificate` 在 `FirstOrder.Derives nativeZF []` 中给出对应闭句。接下来消费该结论迁移原 `exists_force_neg`、`forceFormula_imp` 和强迫 MP。[整仓验收](../verification/forcing-source-density-induction-acceptance.json)

OpenAI 的 `force_of_dense.ex` 已接入原密度归纳谓词。`ForcingSourceDensity.existential_at_condition` 用同一见证 `s` 重组 `q` 处的目标存在式，并消去两次源存在量词。`existential_step_from_runtime` 从实际编译记录闭合原外层守卫和全称式。`existential_kernel_certificate` 在 `FirstOrder.Derives nativeZF []` 中给出对应闭句。完整密度归纳和最终内部 Con 仍待完成。[整仓验收](../verification/forcing-existential-density-branch-acceptance.json)

`ForcingSourceDensity.with_existential_witnesses` 已在实际第二次开式的局部背景中推导 `s ≤ q`。同一背景下取得原名字存在子式的证明。`q` 处目标尾式保留原代码的弱化和同一实际替换查询。原 `force_of_dense.ex` 仍需将该名字存在子式接到 `q` 处的目标构造，并闭合原量词。[整仓验收](../verification/forcing-existential-density-local-transitive-acceptance.json)

`ForcingSourceDensity.with_existential_witnesses` 已将实际第二次开式的成员守卫与 `s ≤ r` 查询对齐到同一偏序行。开式直接复用行的弱化映射和选中列，保留原名字存在子式。原 `force_of_dense.ex` 仍需将传递性推导放入实际见证背景，再保留同一名字见证闭合原量词。[整仓验收](../verification/forcing-existential-density-actual-guards-acceptance.json)

`ForcingSourceDensity.with_existential_witnesses` 已在同一偏序行的 `s` 处打开第二个存在式。其开式保留实际成员、顺序及名字存在子式。原核传递性从该行的背景得到 `s ≤ q` 的代码化推导。原 `force_of_dense.ex` 仍需把开式守卫对齐到该行，传回实际局部背景，再保留同一名字见证闭合原量词。[整仓验收](../verification/forcing-existential-density-second-open-acceptance.json)

`ForcingSourceDensity.with_existential_witnesses` 已把原密度前提的见证 `r` 接到原存在式的反身实例。同一提升偏序提供第二次查询的实际存在尾式，以及包含 `s`、`r`、`q` 的下一层偏序行。原 `force_of_dense.ex` 仍需用开式中的顺序守卫推导 `s ≤ q`，保留同一名字见证并闭合原量词。[整仓验收](../verification/forcing-existential-density-joint-acceptance.json)

`ForcingDensityGuards.with_existential_at_reflexive` 用同一偏序把 `r` 处的原存在强迫式实例化于 `r ≤ r`，保留实际存在尾式的推导及条件、名字两层绑定器的开式记录。原否定分支复用提取出的见证偏序行和局部证明背景。原 `force_of_dense.ex` 仍需将两次见证查询接到同一运行记录，证明 `s ≤ q` 并闭合原量词。[整仓验收](../verification/forcing-existential-density-reflexive-acceptance.json)

`ForcingDensityInstantiation.with_existential_density_witness` 已在 nativeZF 推导中从原密度存在式取得实际见证 `r`、`r ≤ q` 和 `r` 处的原存在强迫式查询。反身实例化与见证消去复用原否定分支的证明。原 `force_of_dense.ex` 仍需在 `r ≤ r` 处取第二个见证，证明其到 `q` 的顺序并闭合原存在式。[整仓验收](../verification/forcing-existential-density-witness-acceptance.json)

`ForcingSourceDensity.negative_kernel_certificate` 已在普通 nativeZF 原核关闭 OpenAI 原 `force_of_dense.neg` 的分支句。它从统一运行记录投影继承的偏序证明，保持实际选中条件和密度见证的查询，量化原编译器的全部对应输出。第 10 阶段还需接完原 `ex`，再关闭完整密度归纳。[整仓验收](../verification/forcing-negative-density-runtime-acceptance.json)

`ForcingSourceDensity.negative_step_from_parent_opening` 接收原否定编译器和实际父式开式，逐一读取三个蕴含的查询。它用同一开式构造外层背景，在对象层反向消去三个假设并全称化，得到背景到原父式码的推导。第 10 阶段还需从统一运行记录提供外层选中条件的偏序证明，再接入原密度归纳谓词。[整仓验收](../verification/forcing-negative-density-outer-closure-acceptance.json)

`ForcingSourceDensity.with_negative_density_transfer` 已消去实际见证的存在量词。由见证背景下的假式，原 Curry 和全称规则生成同一正文的全称蕴含，再用原存在消去规则及实际密度前提，在原作用域推出 `H → ⊥`。仍需从原运行记录构造 `H` 的外层前提并闭合原全称式。[整仓验收](../verification/forcing-negative-density-existential-discharge-acceptance.json)

`ForcingSourceDensity.with_negative_density_transfer` 已消费同一见证处的正、负两条对象推导。它把实际全称否定在 `r` 处实例化，用同一偏序行证明成员守卫和 `r ≤ r`，再由 `ForcingRawNegTail.canonical_code` 确定否定实例中的操作数正是此前得到的 `r` 处正子式，最后以原 Root MP 得到局部背景下的假式。外层前提和量词闭合仍待完成。[整仓验收](../verification/forcing-negative-density-reflexive-contradiction-acceptance.json)

`ForcingSourceDensity.with_negative_density_transfer` 已从原密度开式接通实际见证的单调性回放。它保留同一自由名字表，仅重建偏序的空绑定列，用原 Root 替换规则弱化给定的外层偏序和 `q` 处正子式推导。在实际见证的同一个局部背景下，现可推出 `r` 处原编译的正、负子式。外层局部前提仍需从原运行记录装配，否定分支还需用 `r ≤ r` 消去守卫并完成量词闭合。[整仓验收](../verification/forcing-negative-density-actual-transfer-acceptance.json)

`ForcingDensityInstantiation.with_negative_witness_queries` 从原否定记录取得 `q` 的成员查询，并用实际见证表的重命名弱化查询和原 Root 推导。它生成 `Extra ∧ 见证正文` 的实际对象码，在同一局部背景下推出 `Extra`、`q` 和 `r` 的成员守卫、`r ≤ q` 及 `r` 处的否定子式。接通原单调性还需传递继承偏序和 `q` 处的正子式，随后用 `r ≤ r` 得出矛盾。[整仓验收](../verification/forcing-negative-density-actual-local-acceptance.json)

`ForcingSourceDensity.with_witness_monotonicity` 现在接收见证局部背景下的五条对象推导。它把同一实际偏序行的成员叶 `H1`、`H2` 和顺序叶 `H4` 对应到实际守卫，将继承的偏序查询归约为同一内部替换，并用原四个合取构造得到局部背景到单调性背景的推导。由此在局部背景下得到正子式在 `r` 处的证明。还需从实际打开的见证生成这五条推导，并以 `r ≤ r` 闭合否定分支。[整仓验收](../verification/forcing-negative-density-local-background-acceptance.json)

`ForcingSourceDensity.with_witness_monotonicity` 用原偏序生成器在见证作用域内产生两组实际行，再由原证明上下文构造器生成共同背景。它实际调用原任意内部码单调性归纳，消费给定的正子式证明及其在 `q`、`r` 处的查询，在生成的共同背景下推出 `r` 处的正子式。同一偏序行的 `H4` 已与实际 `r ≤ q` 守卫接通。仍需将见证分支的局部假设接入该背景并闭合自反矛盾。[整仓验收](../verification/forcing-negative-density-witness-monotonicity-acceptance.json)

`ForcingDensityGuards.witness_order_from_row` 消费实际密度见证的顺序守卫和单调性使用的原偏序行。两个查询通过现有内部替换分别归约到同一个裸关系查询，其中左参数为 `r`，右参数为 `q`，得到见证守卫与偏序行 `H4` 的对象码相等。仍需生成见证处的完整运行记录并将该守卫的证明放入共同背景，再传递正子式并以自反性闭合否定分支。[整仓验收](../verification/forcing-negative-density-preorder-leaf-acceptance.json)

`ForcingDensityInstantiation.with_negative_witness_queries` 现在同时交付实际见证的两个守卫。成员守卫在 `r` 处读取。顺序守卫使用实际前缀留下的 `q` 和已供强迫查询使用的 `r` 条件替换表，消去原重绑定后得到同一码的 `r ≤ q` 查询。仍需将这两个守卫与原单调性使用的偏序证明行接通，再完成同背景传递与自反矛盾。[整仓验收](../verification/forcing-negative-density-witness-guards-acceptance.json)

`ForcingDensityInstantiation.with_negative_witness_queries` 串联原否定分支与实际稠密存在式的两次打开，保留见证的成员、顺序守卫和原抽象。实际表头重命名确定弱化后的条件仍是 q。它在同一名字表上提供 q、r 两处的正子式查询及 r 处的否定公式查询，其中 r 处的正子式由现有对象层替换存在性定理生成。仍需在同一背景下用单调性传递证明并以自反性推出矛盾。[整仓验收](../verification/forcing-negative-density-witness-pair-acceptance.json)

`ForcingDensityInstantiation.with_same_name_queries` 从原稠密性记录取得实际见证 `r` 的否定正文查询，并把 `q` 处的正子式弱化到同一名字表。两个查询共享实际自由项基表，各自替换所选条件。该步骤复用原存在开式的重绑定查询及对象层弱化唯一性，后续需用原单调性和 `r≤r` 的原推导推出矛盾并闭合否定分支。[整仓验收](../verification/forcing-negative-density-direct-acceptance.json)

`ForcingDensityInstantiation.with_negative_density_tail` 在同一个新鲜条件下打开原否定正文和原稠密性前提，证明两条实际守卫码相等，并在给定当前背景中的守卫推导时消去它们，得到同一密度存在式的内部推导。`with_fresh_witness_records` 从该存在式的实际查询生成下一层自由作用域和见证项，保留两条内层守卫、重绑定正文及其原抽象。否定分支还需用原单调性和自反性在这个见证处推出矛盾，再闭合原否定公式。[整仓验收](../verification/forcing-negative-density-opening-acceptance.json)

`ForcingSourceDensity.atomic_step_from_runtime` 将成员和相等两条分支接入原 `atSource`。它从实际运行记录和原编译历史取得名字项、载体字段与现行查询，以完整前提码的等式传递同一背景下的内部推导。任意内部实际编译输出均受该归纳谓词量化，闭句由 `atomic_kernel_certificate` 在普通 nativeZF 原推导核重放。原否定与存在量化分支及最终内部 Con 仍需完成。[整仓验收](../verification/forcing-atomic-density-source-acceptance.json)

`ForcingAtomicDenseTemplate.compare_opened_density` 比较原编译前提与共同表上的两份实际展开查询。原子见证体的两个名字像来自同一原绑定表，所选条件由实际内层重绑定给出。两条成员守卫、两条顺序守卫和见证体的码等式经构造器唯一性合成整个稠密性前提的码等式。运行记录现已提供这些查询，前提码等式已用于原子稠密性证书。[整仓验收](../verification/forcing-atomic-density-witness-equality-acceptance.json)

`ForcingAtomicDenseTemplate.with_atomic_witness_query` 从原 `force_of_dense.mem/equal` 的实际密度记录取得见证体查询。在两次作用域提升后，它消去原弱化和条件重绑定，把同一输出码还原为对原强迫原子码的直接查询，保留原名字项和实际的内层条件。该查询已用于 `compare_shell_atomic_witness`。

`ForcingAtomicDenseTemplate.with_inner_order_query` 从原稠密性编译记录和两次实际提升得到内层顺序守卫的直接替换推导。外层条件对应绑定索引 1，内层条件对应绑定索引 0。内层守卫已与共同表上的实际输出得到码等式。[内层守卫码等式验收](../verification/forcing-atomic-density-inner-equality-acceptance.json) [本地验收](../verification/forcing-atomic-density-inner-order-acceptance.json)

`ForcingAtomicDenseTemplate.outer_order_query` 从原稠密性编译和实际外层提升表，导出同一顺序守卫输出的直接替换推导。该推导保留外层提升后的自由项表，并从同一次提升读取绑定的零号条件项。该直接推导已用于比较共同表上的外层顺序守卫，码等式由同一个零号绑定项和两张提升表上的自由项对应推出。[外层顺序守卫码等式验收](../verification/forcing-atomic-density-outer-equality-acceptance.json) [本地验收](../verification/forcing-atomic-density-outer-order-acceptance.json)

`ForcingAtomicDenseTemplate.compare_shell_members` 比较两份实际查询中的两个成员守卫。原条件表的载体项经共同表路由保留。两个绑定各自从实际提升表读取零号条件项，构造器唯一性给出同一对象码。[本地验收](../verification/forcing-atomic-density-members-acceptance.json)

`ForcingDensityInstantiation.with_mixed_shell` 从原密度前提的实际替换中读取两层提升表及五个子查询。`ForcingAtomicDenseTemplate.with_quoted_shell` 从原子稠密性证明的实际模板码取得同样的六个构造步骤。`raw_shell_eq` 用五个实际叶码的对象相等式推出完整前提码相等。两个成员守卫的结果见上文。[本地验收](../verification/forcing-atomic-density-shell-acceptance.json)

`ForcingDensityCode.with_atomic_rebound` 消费统一密度编译的实际见证体记录。在第一层绑定替换中，用实际名字项像和恒等自由项表重组原子编译。在第二层用同一运行记录的条件替换表，把最终见证体码读成对原成员／相等模板的直接查询。下一步是证明统一密度查询与已有原子稠密性证明在共同表上的完整前提码相等。[本地验收](../verification/forcing-atomic-density-rebound-acceptance.json)

`ForcingDensityGuards.kernel_certificate` 将当前条件实例的两个实际守卫码与同一条件、同一张表上的原守卫查询对齐。在给定两条守卫的内部证明时，它用原规则消去两层蕴含，得到同一个存在式尾部的证明。`member_from_proof` 已能将同一条件和载体的成员性证明传输到这个实例的成员守卫。新验收的 ForcingDensityGuards.tail_from_row 从同一背景 G 提取预序和所选条件成员性，沿原表更新保留载体字段。给定原自反性正文及两个原生子查询，它构造实际自反性实例，消去两个守卫并得到 G → 同一个存在式尾部。ForcingDensityGuards.with_reflexive_instances 已从原预序的实际编译记录取出同一自反性正文及两个子查询，并在所选条件处生成两项原生实例。ForcingDensityGuards.reflexive_member_agrees 已证明成员性实例码与实际密度成员守卫码相等。两者使用同一所选条件，且原条件槽更新保留载体字段。ForcingDensityGuards.reflexive_order_agrees 也已证明顺序实例码与实际密度顺序守卫码相等。ForcingDensityGuards.tail_from_compilers 从原编译记录构造两个守卫的证明并消去它们，得到 G → 同一个存在式尾部的内部证明。ForcingDensityGuards.falsum_from_density_records 从同一选定条件的编译及实例记录，把 G → 同一存在式尾部的内部证明变换成 G → 原 ⊥ 码的内部证明。该证明复用原绑定转换、全称化、第 24 条逻辑公理与 MP。整条原密度归纳及最终 Con 尚待装配。见[假常元见证消去验收](../verification/forcing-falsum-acceptance.json)。合取分支中，ForcingDensityCode.with_conjunct_compiler 从同一父代入记录取得两个子码，用原载体和顺序守卫构造所选子公式的密度编译记录。ForcingDensityGuards.conjunction_exists_from_witness 用实际开绑定和子式实例，将父存在式的见证传给左或右子公式。ForcingDensityGuards.conjunction_exists_from_compiler_shells 已从父、子实际编译记录的存在式尾部生成开绑定，用同一张弱化代入表证明两份前缀代入表相等，再用原见证和两个相同守卫构造父存在式到所选子存在式的内部证明。ForcingDensityGuards.with_conjunct_density_proof 已将外层全称稠密性前提传至任一实际子式，同时产生子式的原编译记录、同表代入结果和同一背景下的内部证明。ForcingSourceDensity.conjunction_step 从真实编译历史读取两个较小的源码，实例化两条对象归纳假设并用原合取规则生成同一背景下的结论。封闭推导已在 nativeZF 原核重放。见[源码合取归纳步验收](../verification/forcing-source-density-conjunction-acceptance.json)。见[外层全称传输验收](../verification/forcing-conjunction-outer-acceptance.json)、[实际存在式开绑定验收](../verification/forcing-conjunction-openings-acceptance.json)和[合取见证验收](../verification/forcing-conjunction-witness-acceptance.json)。见[顺序守卫及消去验收](../verification/forcing-reflexive-order-acceptance.json)。见[成员守卫验收](../verification/forcing-reflexive-member-acceptance.json)。见[自反性实例验收](../verification/forcing-reflexive-instances-acceptance.json)。见[本批验收](../verification/forcing-density-tail-acceptance.json)。见[守卫验收](../verification/forcing-density-guards-acceptance.json)。

`ForcingDensityInstantiation.kernel_certificate` 读取原稠密性公式的实际全称码，用同一张替换表的指定条件槽作为实例项。它生成 `G → 实例` 的原内部证明，并保留该实例中两个守卫和存在式尾部的精确查询。Windows 整仓验收已通过。两个守卫的原查询对应见上述证书。见[当前条件实例验收](../verification/forcing-density-instantiation-acceptance.json)。

`ForcingSourceDensityConstant.truth_kernel_certificate` 在普通 nativeZF 原核内，从原编译及实际混合查询取得真常元的内部 `G → 输出` 证明，允许任意内部自由作用域。`false_from_compiler` 在实际假常元查询上保留同一 `⊥` 码和原稠密性见证记录。ForcingSourceDensity.falsum_step 现已从同一原稠密性编译查询生成并接入这些记录。ForcingSourceDensity.falsum_step_from_runtime 已从现有运行记录读取同一预序的自反性查询和原表的载体字段，在实际条件消去两条守卫和存在式并推出准确的 ⊥ 输出。封闭推导已在 nativeZF 原核重放。见[假常元运行记录验收](../verification/forcing-source-density-falsum-runtime-acceptance.json)。ForcingSourceDensity.truth_step 也已接入同一对象归纳谓词。见[源码常元归纳步验收](../verification/forcing-source-density-constants-acceptance.json)。两项已通过 Windows 整仓验收。见[常元验收](../verification/forcing-constant-density-acceptance.json)。

`ForcingDensityCode.kernel_certificate` 在 nativeZF 原核中为任意内部强迫公式码构造原 `force_of_dense` 的稠密性前提。它插入两层条件绑定，只在见证正文中替换指定条件槽。`ForcingDensityCode.from_tables` 使用同一份实际替换表生成该前提的查询码。两项已随主入口通过 Windows 整仓验收。全内部公式码的稠密性推导尚未闭合。见[稠密性前提验收](../verification/forcing-density-code-acceptance.json)。

`ForcingSourceMonoInduction.kernel_certificate` 已通过模块级 `--trust=0`。它在原运行记录下，用对象 ω 成员归纳覆盖全部内部公式码，沿用原编译器各分支和两份实际替换。`ForcingAtomicDenseTemplate.kernel_certificate` 也已通过同一检查，覆盖成员与相等的稠密性分支，在对象层生成较旧条件查询和实际稠密性码，并推出当前条件的原子结果。两项均已通过 Windows 整仓验收，共 3,375 项构建任务、40,030 项声明，零警告。见[本批验收](../verification/forcing-source-mono-and-atomic-density-acceptance.json)。

`ForcingSourceMono.atomic_kernel_certificate` 在 nativeZF 原推导核中覆盖成员与相等分支。原递归编译器的同一实际输出分别在两张条件覆写表上查询。证明从原预序行读出 `Pre`、`q ∈ P`、`q ≤ p`，与两份原子查询共用一张项像表，再在 `oldCtx 3` 下消去四层蕴含。见[原子分支验收](../verification/forcing-atomic-source-induction-acceptance.json)。

`NativeProofQuotation.from_derives` 已把固定的 nativeZF 原推导按六条 Hilbert 规则回放到原证明码。成员和相等的单调性复用 `ForcingAtomicBasic` 的既有证明。实际混合替换给出同一内部项像表与输出码时，`atomic_monotone_kernel_certificate` 在 nativeZF 中产生该输出的原证明节点，并在自由作用域为空时给出 `Root`。见[验收报告](../verification/native-proof-quotation-acceptance.json)。

负式与存在式的原构造码已推出 `ForcingSourceMono.atSource`。两支调用原编译总性和 `ForcingCodeUnary.unary`，并从同一 `ForcingGlobalWeakening` 输入生成弱化布局和两份覆写记录。预序行保留其空绑定表，父式在任意内部作用域生成绑定列，两者共用原来的自由底表。源条件的两份替换判断仍是输入。见[源构造分支验收](../verification/forcing-modal-source-induction-acceptance.json)。

## 已完成，必须复用

`InternalAxiomProof.from_native_quotation` 已覆盖七条固定公理及每个标准外部索引的分离和收集实例。`InternalProofTemplates.from_logical_quotation` 已覆盖 27 类逻辑公理。`ForcingAtomCode.member_output/equal_output` 已从原分派记录恢复同一字段的实际原子编译记录。

- 原第1–9阶段已验收资产依原阶段表保留；包括原L于ZF解释及全公理模式、实际具体系统、Assigned商与第9阶段模型应用，不重新迁移或重建。
- 原完整negative/existential compiler、同一预序三次native实例／五IMP行、bare-R／member／domain／child查询对应、完整raw尾部两层EX及跨条件比较均已完成；ForcingExistTailComparison.from_queries/raw_kernel_certificate生成消去两次全部trace和canonical见证。
- ForcingProofContext生成六个实际上下文合取码，完成重排、只对r-local的Curry及实际raw尾部证明传输；ForcingProofUniversal生成同一Curry正文及实际原mode3抽象并消费guarded forall。
- ForcingScopeIdentity完成全内部独立作用域恒等与同一闭G提升；ForcingFreshBackground.derive从实际weakening产生消去十三见证并证明abstracted(W,G)，已消去全局抽象答案／类型前提。
- ForcingReindexedImages复用原TermImagePushBoth／图解码／编码，产生六个实际图及列表见证，复用已有完整公式相消；ForcingWeakenedImages进一步产生原首槽弱化码／真实索引图，推导两次实际源查询的原weakened对应并消费全称化。不得再把项像图、index realization、弱化／抽象相消或完整公式归纳列为待实现。

## 当前真正缺口与依赖顺序

1. 将原强迫规则回放与全内部 ZF/U 公理实例接入已有六规则证明树归纳，覆盖任意内部／非标准证明码。已有逐实例公理证书、全码单调性与稠密性、否定存在见证及强迫蕴涵继续作为输入。
2. 用同一具体系统消去证明背景，得到 `InternalConsistency.reduction`，再调用已验收的封闭门得到 `InternalConsistency.goal`。
3. 原核主句、量词、依赖及固定源对应验收满足后进入原第 11 阶段终验。

## 当前可核验材料

- [已验收裸R／完整canonical Global与实际forall消费](../verification/forcing-global-weakening-acceptance.json)：39719项声明，零警告，九命令及五项trust=0通过。
- [上一批全内部项像／公式比较](../verification/forcing-reindexed-images-acceptance.json)及[首槽相消](../verification/forcing-fresh-background-acceptance.json)。
- [Linux CI实际完成回执](../verification/ci-proof-universal-remote-acceptance.json)：远端613a6f0，39573项声明、零警告；后续提交CI以实际作业终态为准。

- [原源码合取单调性归纳分支](../verification/forcing-conjunction-mono-acceptance.json)：39728项声明，零警告；子公式归纳假设未消去，整体mono／Con未证明。

- [源公式码常元基例及合取步骤](../verification/forcing-source-mono-acceptance.json)：39739项声明，零警告；指定运行框架上的源子归纳假设保留，整体mono／Con未证明。

- [原字面双守卫与实际mode3／forall消费](../verification/forcing-nested-guard-acceptance.json)：39751项声明，零警告；完整新父公式查询匹配仍未证明。

- [新鲜三操作逆向及实际嵌套Root消费](../verification/forcing-fresh-opening-inverse-acceptance.json)：39774项声明，零警告；完整raw父查询到所需实例化记录仍未完成。
