# #h-bdb12a41f8924ed7 次直嵌入的核商识别及逐坐标自然同构

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/03_products_and_subdirect_embeddings.md 第173–182行练习3.5与 SOLUTIONS.md 第251–281行完整配对题解；固定源、独立严审树084d74a79e7e64dd80d77ee0eb3a00630ffeca20、HEAD/当前全文和配对块字节相同。

命题 #h-1c07f2d116470b5b（练习3.5：次直嵌入的核商识别及逐坐标同构）：设 e:A→∏ B_i 为任意实际代数签名上的次直嵌入，即真语言同态单射且所有坐标同态 π_i e 满射。令 θ_i=ker(π_i e)。则这些是真同余，其交为相等关系。实际核商 A/θ_i 到 B_i 的映射 [a]↦π_i e(a) 是真实语言同构 φ_i。逐坐标应用 φ_i 形成积上的真实语言同构，其与商积对角映射复合后恰等于原先的实际 e。结论覆盖任意类型指标（当然涵盖题目的有限 n≥1）及任意独立源/目标宇宙，签名须是代数语言，无额外正元数约束。

证明：复用 @h-ac06c374e15ac0e2 的真实 productCoordinateHom、languageHomKernel 及实际核族交 iff 原积 Hom 单射，故每个 θ_i 的类型就是实际代数同余，关系恰为 e(x)、e(y) 第 i 分量相同；单射得 sInf (Set.range θ)=⊥。为任一实际语言同态 f，复用 @h-3933f0ac7c67ad53 的真正 quotientFactorHom 对其实际核同余构造商因子同态 surjectiveKernelFactor，代表类值严格为 f(a)，故保持所有正和零元数运算。任取两个同值的商元素并选择代表，由核关系与 Quotient.sound 得等类，证明单射；若 f 满射，任取目标值的原像类便给因子满射。复用 algebraHomEquivOfBijective 得实际语言 Equiv，逆自然也保全部实际基本运算。对每个坐标同态施用此构造，给题中明确的 φ_i 及其代表元公式。

使用 Mathlib Equiv.piCongrRight 将真实坐标语言 Equiv 组合成底集的依赖乘积等价，并对任意实际语言函数符号及任意输入逐坐标验证运算保持；代数语言没有关系符号。于是得到实际语言 Equiv，而非仅仅集合双射，正逆的坐标行为均逐项证明。实例化坐标 φ_i 得到 subdirectProductEquiv，复用 @h-0e14a02732df4a1a 的实际 quotientFamilyMap 表示自然商积对角同态。逐点逐坐标利用代表元公式，证明两实际语言 Hom 的严格等式 subdirectProductEquiv.toHom.comp quotientFamilyMap=e；把交底、全部坐标同构代表值及整个交换图写成一个原命题式的结论。完整匹配题干和配对题解，并未重复实现已验证的同余或底集一般商工具。
