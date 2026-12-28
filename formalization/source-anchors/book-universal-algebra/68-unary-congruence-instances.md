# #h-925bc4fd18334f93 单一关系与全部恒等式实例的商区别

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/04_free_term_algebras.md 第131–135行练习4.3及 books/universal-algebra/SOLUTIONS.md 第309–315行完整题解；固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-f02a36b4a83c390c（练习4.3：单一关系生成的同余与恒等式全体实例生成同余之区别）：真实签名只有零元 e 与一元 s，X={x}。实际 T 是该语言在单变量上的项代数，ρ 是仅包含 (s(x),x) 的最小同余，θ 是由恒等式 s(x)≈x 的全部代入实例生成的实际最小同余。则 T/ρ 不满足指定恒等式，ρ<θ；T/θ 真实恰有 [x] 和 [e] 两个不同元素，其零元为 [e]、一元运算为恒等函数。

证明：构造真正 FirstOrder.Language 的一元函数和常量符号，构造实际 eTerm 和 stepTerm，按 Mathlib Term.realize 的定义核验求值分别为原始解释 actualE 和 actualStep，实际一次替换 stepTerm(t) 的结果恰是 stepTerm(t.subst σ)。取 Unit 为单变量类型，xTerm 为其唯一变量。定义 unaryIdentity 为具体这一对真实项的单元集合，真实 ModelsFixedEquations 当且仅当一元实际运算对所有元素是恒等。利用旧域真实同余格 h-ae14579d173e8ef6 的 AlgebraCongruence.generated 定义 ρ，只包含真实指定项对；证明其含指定对且是其中最小。利用 @h-480d37c6f415787d 的语法自由商定义 θ，确为同一真实恒等式的全部代入实例所生成的同余，两个构造严格分开。

对 ρ 的反例，实际 Bool 代数取 e=true，s 恒为 false，变量 x 赋值 false。直接复用 @h-3933f0ac7c67ad53 的真实项求值 Hom（以及其使用的真实同态核）；该 Hom 使 s(x)、x 等像，由 ρ 最小性知 ρ 包含于其真实 kernel。实际计算 h(s(e))=false，h(e)=true，所以真实商类 [s(e)]ρ 与 [e]ρ 不同。取商中真实赋值 x↦[e]ρ，由 @h-eaccc62f80d3dcc0 的真实满商投影、真实项求值保同态及一次代入等式，s(x) 在此赋值处精确等于 [s(e)]ρ，x 等于 [e]ρ；因二者不同，实际商 T/ρ 不满足 unaryIdentity。

对 θ，由此前语法商定理该真实商满足 E，且任意真实项 r 作单变量替换都给 [s(r)]θ=[r]θ。实际 ρ≤θ 由 θ 含名义对及 ρ 最小性得；ρ 区分 [s(e)]、[e] 而 θ 把它们合并，故真严格包含 ρ<θ。另以实际项结构归纳：唯一变量项是 x，常元项是 e，一元函数项只有唯一子项，给出每个真实 t 等于 step^n(x) 或 step^n(e)，其中 n≥0。再对 n 归纳用上述实际每一步合并，证明真实商的每个元素等于 [x] 或 [e]。取另一个实际 Bool 结构，e=true，s 为 id；明确满足指定理论。在 x=false 赋值下由语法商的真实唯一延拓得到实际 Hom thetaTestHom，确切将 [x] 送到 false、[e] 送到 true，所以两类不同。由已证明的二元枚举和精确像值知这是真正双射语言同态，以实际 algebraHomEquivOfBijective 得真实语言同构。Mathlib Nat.card_congr 给实际商的精确基数2；具体商零元实际等于 [e]（代表元运算公式），真实一元运算为恒等（由该商满足指定恒等式）。完整匹配题面及题解全部结论，非把数学关系对的普通同余闭包当成恒等式全实例闭包；复用已有真实项、商、同余及语法自由商，新增独立具体反模型与真实二类计算。
