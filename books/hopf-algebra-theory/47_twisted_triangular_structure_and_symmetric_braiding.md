# 第四十七章　从余乘扭转得到三角结构：不余交换的代数也能有对称的张量编织

普通群代数的余乘是余交换的，因此它的两个左模张量后，可以直接交换因子而依旧得到模同态。但是上一章构造了一个非余交换的十六维 Hopf 代数，单纯交换两个张量因子已不必然保持作用；这并不意味着对称编织无从定义。原张量范畴与扭转张量范畴之间的等价允许我们把原来的交换映射运送过去，只是交换之前还要插入一个可逆的代数作用元。这个元就是普适 $R$ 矩阵。本章给出其明确公式、三角约束和 Yang–Baxter 方程，再把它落实到具体二维模的张量平方，区分普通交换与带符号交换。

## 47.1 由对称张量结构运输出新的编织

设 $H_0$ 是余交换双代数，$\Delta^{\mathrm{op}}=\Delta$，$J$ 为[归一化扭转元](45_drinfeld_twists_from_abelian_subgroup_cocycles.md)，记 $H=H_0^J$。用 $\tau$ 表示张量因子翻转（本章在谈具体半直积时以 $\eta$ 表示群中二阶元素，避免混淆），令 $J_{21}=\tau(J)$，定义
$$
 R=J_{21}J^{-1}\in H\otimes H.
$$
这是可逆元。因为 $\Delta$ 余交换，直接计算
$$
 \Delta^{J,\mathrm{op}}(h)=J_{21}\Delta(h)J_{21}^{-1}
 =R\Delta^J(h)R^{-1}.
$$
因此对任意两个左模 $V,W$，
$$
 c_{V,W}:V\otimes_J W\longrightarrow W\otimes_J V,\qquad
 c_{V,W}=\tau_{V,W}\circ(R\cdot)
$$
是可逆模同态。确实，$R\Delta^J(h)=\Delta^{J,\mathrm{op}}(h)R$ 保证先作用 $R$、再翻转时与 $h$ 的作用交换。它在模同态下自然，因为每个模同态都与各个代数元素作用交换。再由
$$
 R_{21}R=(JJ_{21}^{-1})(J_{21}J^{-1})=1\otimes1
$$
知 $c_{W,V}c_{V,W}=\operatorname{id}$。

这里不仅有可逆翻转，还必须检查它与三重张量结合相容。上一章已经证明恒等底层函子 $\mathcal F:H\text{-mod}\to H_0\text{-mod}$ 具有张量结构映射
$F_{V,W}:\mathcal F(V)\otimes\mathcal F(W)\to\mathcal F(V\otimes_J W)$，由 $J$ 作用给出，并满足结合约束。旧的交换映射 $\tau$ 是对称编织，于是新映射应为
$$
 F_{W,V}\circ\tau_{V,W}\circ F_{V,W}^{-1}
 =\tau_{V,W}\circ(J_{21}J^{-1}\cdot)=c_{V,W}.
$$
新映射的两个六边形恒等式可由旧翻转运输得到：在六边形图的每个三因子顶点，插入从旧三重张量到新三重张量的识别，即两个 $F$ 的复合；左右两种括号给同一识别正是扭转方程。每条新编织边在此外层识别下变回旧翻转边，单位边也由归一化条件变回恒等。所以两个新六边形分别由普通翻转的两个六边形得到。这也明确解释了为什么非余交换并不排除对称编织。

## 47.2 普适 R 矩阵恒等式与 Yang–Baxter 方程

用三重张量记号 $R_{12},R_{13},R_{23}$ 表示把 $R$ 放入指定的两个张量位置，其他位置放单位。令 $\widetilde\Delta=\Delta^J$。编织的两个六边形等价于下面的恒等式：
$$
 (\widetilde\Delta\otimes\operatorname{id})(R)=R_{13}R_{23},
 \qquad
 (\operatorname{id}\otimes\widetilde\Delta)(R)=R_{13}R_{12}.
$$
为见这一点，把左侧第一式中的 $R$ 看成作用于 $(U\otimes_J V)\otimes_J W$，再翻转块 $(U,V)$ 和 $W$，所得就是 $c_{U\otimes_J V,W}$。六边形右侧先通过 $c_{V,W}$ 再通过 $c_{U,W}$，在最后共同的置换 $(U,V,W)\mapsto(W,U,V)$ 之前，两个作用元按次序为 $R_{23}$、$R_{13}$，复合对应右边乘积 $R_{13}R_{23}$。比较后消去共同置换。第二式同理用 $c_{U,V\otimes_J W}$，先交换 $U,V$，再交换 $U,W$，乘积为 $R_{13}R_{12}$。这给出各三因子模上的作用等式；特别取三因子都是左正则模，在 $1\otimes1\otimes1$ 上求值便恢复张量代数中严格的元素等式。

另有 $\Delta^{J,\mathrm{op}}(h)=R\Delta^J(h)R^{-1}$ 及 $(\varepsilon\otimes\operatorname{id})R=(\operatorname{id}\otimes\varepsilon)R=1$。这些就是本约定下的普适 $R$ 矩阵恒等式；$R_{21}R=1$ 使其成为**三角**结构，而不仅是拟三角结构。它还蕴含代数形式的 Yang–Baxter 方程
$$
 R_{12}R_{13}R_{23}=R_{23}R_{13}R_{12}.
$$
证明是翻转第一式的前两坐标，得到 $(\widetilde\Delta^{\mathrm{op}}\otimes\operatorname{id})(R)=R_{23}R_{13}$。而由 $\widetilde\Delta^{\mathrm{op}}=R\widetilde\Delta R^{-1}$，同一左侧又等于
$R_{12}(\widetilde\Delta\otimes\operatorname{id})(R)R_{12}^{-1}
 =R_{12}R_{13}R_{23}R_{12}^{-1}$。整理即得方程。这里乘积和次序来自实际的编织，不需要假定三个 $R$ 张量元彼此交换。

## 47.3 交换子群余循环所产生的带符号编织

现在取上一章的交换子群构造，$J=J_\sigma$。由正交幂等展开立即得到
$$
 R=\sum_{\alpha,\beta}
 \frac{\sigma(\beta,\alpha)}{\sigma(\alpha,\beta)}
 e_\alpha\otimes e_\beta.
$$
定义 $b(\alpha,\beta)=\sigma(\beta,\alpha)/\sigma(\alpha,\beta)$。由于字符群 $X$ 交换，余循环方程使 $b$ 关于每个变量都为群特征标函数，即为双特征标。具体证明第一变量：用三次余循环方程将分子、分母改写为
$$
 \begin{aligned}
 \sigma(\gamma,\alpha\beta)
 &=\frac{\sigma(\gamma,\alpha)\sigma(\gamma\alpha,\beta)}{\sigma(\alpha,\beta)},\\
 \sigma(\alpha\beta,\gamma)
 &=\frac{\sigma(\beta,\gamma)\sigma(\alpha,\beta\gamma)}{\sigma(\alpha,\beta)},\\
 \frac{\sigma(\gamma\alpha,\beta)}{\sigma(\alpha,\beta\gamma)}
 &=\frac{\sigma(\gamma,\beta)}{\sigma(\alpha,\gamma)}.
 \end{aligned}
$$
二者相除即为 $b(\alpha,\gamma)b(\beta,\gamma)$；第三行使用交换性及余循环方程于 $(\alpha,\gamma,\beta)$。第二变量的乘性由 $b(\beta,\alpha)=b(\alpha,\beta)^{-1}$ 得到。此外 $b(\alpha,\alpha)=1$。由于 $J_\sigma$ 与 $\Delta(e_\chi)$ 都位于交换子代数 $kA\otimes kA$，此处 $\Delta^J(e_\chi)=\Delta(e_\chi)$。所以两条 $R$ 迭代余乘恒等式也可以直接由 $b$ 的双乘性逐系数核对。

一个群代数模 $V$ 可按 $A$ 的字符权空间分解为 $\bigoplus_\alpha e_\alpha V$。若 $v\in e_\alpha V,w\in e_\beta W$，则
$$
 c_{V,W}(v\otimes w)=b(\alpha,\beta)\,w\otimes v.
$$
在[十六维例子](46_twisted_group_algebra_coalgebra_blocks_and_tensor_equivalence.md)中，$\sigma(p,q)=(-1)^{p_1q_2}$，所以 $b(p,q)=(-1)^{p_1q_2+p_2q_1}$。选一个二维简单模 $V$，其两条 A 权空间权重为 $p=(1,1,0),q=Tp=(1,0,1)$；原群中二阶元素 $\eta$（上一章记作 $\tau$）交换两条权线，故可取权基 $v_p,v_q$。则 $b(p,p)=b(q,q)=1$，而 $b(p,q)=b(q,p)=-1$。在 $V\otimes_J V$ 中，新的交换映射分别固定 $v_p\otimes v_p,v_q\otimes v_q$，并把两个混合张量彼此交换同时乘负一。因此特征值 $+1$ 的子空间有三维，基可取这两个纯张量与 $v_p\otimes v_q-v_q\otimes v_p$；特征值 $-1$ 的子空间由混合张量的和生成，为一维。新的对称与交替张量空间的维数与普通翻转相同，但具体哪个向量属于哪个空间发生了改变。

## 习题

<div data-mb-exercise="ch47-ex01">

由 $R=J_{21}J^{-1}$ 直接计算 $R_{21}R$，再从 $\Delta^{J,\mathrm{op}}(h)=R\Delta^J(h)R^{-1}$ 解释为何 $c_{V,W}=\tau(R\cdot)$ 是模同态。

</div>

<div data-mb-exercise="ch47-ex02">

从两条普适 $R$ 矩阵迭代余乘恒等式中的第一条和共轭恒等式，逐步导出 Yang–Baxter 方程，写明前两坐标翻转如何改变乘积。

</div>

<div data-mb-exercise="ch47-ex03">

在交换字符群 $X=(\mathbb Z/2)^3$ 上，令 $b(p,q)=(-1)^{p_1q_2+p_2q_1}$。求所有满足 $b(p,q)=1$ 对每个 $q$ 均成立的 $p$；核对 $b(p+p',q)=b(p,q)b(p',q)$。

</div>

<div data-mb-exercise="ch47-ex04">

对正文的二维模，按基 $v_p\otimes v_p,v_p\otimes v_q,v_q\otimes v_p,v_q\otimes v_q$ 写出 $c_{V,V}$ 的矩阵，并计算其平方、迹和正负特征空间的维数。

</div>

<div data-mb-exercise="ch47-ex05">

设 $\sigma'$ 与 $\sigma$ 相差二阶余边界 $\nu(\alpha)\nu(\beta)/\nu(\alpha\beta)$，证明由它们得到的双特征标 $b',b$ 一致。解释为何此结论用到了字符群的交换性。

</div>
