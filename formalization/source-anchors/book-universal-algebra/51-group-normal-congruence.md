# #h-6369b448d921b917 群语言同余与正规子群

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/06_congruence_lattices_and_malcev_terms.md 第117–121行练习6.2与同修订 SOLUTIONS.md 第393–401行完整配对答案；固定源、独立严审树、当前源全文字节相同。

命题 #h-24f91d0b951a2763（练习6.2：实际群签名同余由正规单位类刻画）：在任意不必交换的群 G 的实际乘法、逆元、单位语言中，每个正规子群 N 给出核同余 θ_N，且 a θ_N b 当且仅当 ab⁻¹∈N；实际商群自然语言同态 G→G/N 的核即 θ_N。所有实际语言同余由其单位元类唯一得到，而这一类为正规子群，故正规子群按包含与真实语言同余按包含序同构。两正规子群的同余交为 θ_(N∩M)，同余并为 θ_(NM)，其中真实正规子群上确界的底集正是集合乘积 NM。

证明：构造真正群语言，函数符号有零元 one、一元 inv、二元 mul，按群结构解释。复用 @h-5a5717608783d8a5 与 h-ae14579d173e8ef6 的实际语言同余和完备格。任一实际 AlgebraCongruence 的乘法相容性给出 Mathlib 原生 Con；反向任一 Con 对单位由自反、乘法由 Con.mul、逆元由 Con.inv，故真语言相容。两方向底层 Setoid 不变，严格互逆且保持、反映关系包含，得到真正语言同余与 Mathlib Con 的序同构。直接复用 Mathlib 已有 Con.subgroup、正规性及 Subgroup.orderIsoCon，将该序同构与已有正规子群序同构组合；不重新建立 Mathlib 的标准正规子群理论。对实际语言同余，单位类正是所对应 Con 的 subgroup；把 a,b 两边同时右乘 b⁻¹ 与同时右乘 b 分别给出 aθb iff ab⁻¹ 属于该单位类。已有 Mathlib QuotientGroup.con_subgroup 与 Con.subgroup_quotientGroupCon 保证单位类与正规子群所诱导的关系严格互逆。

实际群同态转为同一语言中的 Hom，只需使用 Mathlib 的 map_one、map_mul、map_inv，因无关系符号，余条件为空。取真实商群同态 QuotientGroup.mk'。复用 @h-ac06c374e15ac0e2 已有真语言同态核；它的真语言核按关系即商值相等，与 θ_N 关系的差条件由 Mathlib QuotientGroup.eq_iff_div_mem 一致，故两实际同余相等（底层 Setoid 外延）。序同构给正规子群包含与同余包含的充要关系，并且真实任意同余都由单位类得到。由此用上下界的泛性质，真实同余交与正规子群交对应，真实同余并与正规子群并对应。直接复用 Mathlib Subgroup.mul_normal，后者真实正规子群并的底集就是 N·M，且 Mathlib 标准正规性实例保证该并仍正规。因而实际同余并的关系精确为存在 n∈N,m∈M 使 nm=ab⁻¹；同余交的关系精确为差同时在两个子群内。

完整覆盖练习6.2及配对答案。增益是教材现有实际 FirstOrder 语言及 AlgebraCongruence 与 Mathlib 原生 Con/正规子群理论的严谨对接、真实商同态核以及源中交/积关系的准确表达，不重复形式化标准正规子群对应定理或子群乘积定理。
