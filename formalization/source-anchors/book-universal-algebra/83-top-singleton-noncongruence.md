# #h-10dd330ecf2ab269 顶元单类的格方块等价关系不构成同余

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/02_congruences_and_quotients.md 第172–176行练习2.2与 SOLUTIONS.md 第95–108行完整配对题解；固定源、独立严审树084d74a79e7e64dd80d77ee0eb3a00630ffeca20、HEAD/当前全文及配对块字节相同。

命题 #h-447ea737d8dda5e1（练习2.2：方块的顶元单类等价不构成同余）：令 L={0,1}² 具逐坐标交并和恰一个零元运算，值为 t=(1,1)。把 t 单独成一类、其余三元素成另一类得到真实 Setoid θ。则 θ 与交及该零元运算均相容，但与并不相容，因而不是整个实际代数的同余。实际 Quotient θ 上不可能另赋同签名的运算使 Quotient.mk θ 为真实同态。

证明：构造实际交、并及给定标号族常元的语言（常元类型取 Unit，故本题恰一个零元符号），在实际格 Bool×Bool 上解释为逐坐标格交并及常元 t，不引入任何别的符号。定义 topFlag(x) 判断 x=t，并以真实 Setoid.ker topFlag 构造等价关系；证明两个元素相关 iff 同为 t 或同不为 t，严格匹配两类。对实际交运算，topFlag(x⊓y)=topFlag(x)∧topFlag(y)，按四元素格的有限值归约可证（交等于顶元 iff 两输入均为顶元）。两个输入元组逐位置 θ-相关时，两个布尔标志各不变，故交的输出标志相等，是真实同一交运算的兼容式；零元运算的两个空输入都给 t，实际输出自反相关。

在真实并运算的两个输入元组 ((1,0),(0,1)) 与 ((0,0),(0,1)) 上，逐坐标两个输入 θ-相关，但前一实际运算值为 t，后一为 (0,1)，不同关系类。以真实 interpretedFinitaryOperations 中的并符号作为不相容见证，推出 ¬ IsLanguageCongruence；这不是只证明某张候选商表有误。直接复用 @h-50af32366ce1eba3 已严格验证的商结构存在 iff 同余定理（包含实际自然 Hom 的必要性），由非同余严格推出 ¬∃ S:actual Structure(Quotient θ), NaturalProjectionHom θ S，即不论另行如何设置同签名运算，均无自然语言同态。完整匹配原题和配对证明。
