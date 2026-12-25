# 第三百三十二章　Schur 特征标、Young 规则与分支：怎样仅从对称函数恒等式识别对称群的全部不可约表示？

Frobenius 特征映射把对称群的诱导乘积变成对称函数的普通乘积，并将 Young 子群的平凡诱导表示送为完全齐次函数的乘积。Schur 函数既有 Jacobi–Trudi 行列式，又在 Hall 内积下正交归一。把这些事实放在一起，我们可以不先构造 Specht 模，直接证明每个 Schur 函数的逆像恰是一个不可约特征标。随后用表计数解释其维数、计算特征标、分解置换表示，并用单格添加、删除刻画相邻对称群的诱导与限制。

## 332.1 有限群特征标的两个代数性质

所有表示都取有限维复表示。对有限群 $G$ 的任一表示，可以在空间任取正定 Hermitian 内积，再对群元素作用的内积求平均，得到 $G$-不变的内积。因此每个不变子空间的正交补也不变，逐维归纳得到表示分解为不可约表示的直和（Maschke 半单性在复数域中的证明）。

对两个表示 $U,V$，考虑 $\operatorname{Hom}_{\mathbb C}(U,V)$ 上的群作用
$$
 g\cdot T=\rho_V(g)T\rho_U(g)^{-1}.
$$
其不动部分恰是 $G$-等变线性映射空间 $\operatorname{Hom}_G(U,V)$。平均算子 $|G|^{-1}\sum_g g\cdot$ 是投影到不动部分的幂等算子，故其迹等于该不动空间维数。单个作用的迹为 $\chi_V(g)\overline{\chi_U(g)}$（可在同一表示的特征值或矩阵基中核对；$\chi_U(g^{-1})=\overline{\chi_U(g)}$ 来自群元素可酉化）。于是得到
$$
 \langle\chi_V,\chi_U\rangle_G
 =\dim_{\mathbb C}\operatorname{Hom}_G(U,V).
 \tag{332.1}
$$
若 $U,V$ 均不可约，由 Schur 引理，这个维数在二者同构时为一、否则为零：非零等变映射的核和像均为不变子空间，故必同构；不可约复表示的任一自同态有一个特征值，将其减去相应标量后有非零核，故原自同态只能为标量。这给出不可约特征标之间的正交归一性。

虚特征标是有限个真正特征标的整数线性组合。由半单性，每个虚特征标可写为不可约特征标的整数线性组合 $\sum_i a_i\chi_i$（$a_i$ 允许为负）。式 (332.1) 说明其范数平方为 $\sum_i a_i^2$。特别地，若一个虚特征标的范数平方恰为一，那么它必等于某个不可约特征标或它的负号。这是下文最关键的识别准则。

## 332.2 Schur 函数的逆像是虚特征标

固定 $n\ge1$ 和划分 $\lambda\vdash n$，记
$$
 \chi^\lambda=\operatorname{ch}_n^{-1}(s_\lambda),
$$
其中 $\operatorname{ch}_n$ 是[第 331 章的 Frobenius 特征映射](331_frobenius_characteristic_and_induction_product.md)。目前它依类函数空间定义；本节先证明虚特征标性质，再据此在下一节证明它恰为不可约特征标。

由[第 152 章的 Jacobi–Trudi 公式](152_semistandard_tableaux_schur_and_jacobi_trudi.md)，
$$
 s_\lambda
 =\det(h_{\lambda_i-i+j})_{1\le i,j\le r},\qquad r\ge\ell(\lambda).
$$
展开行列式，每一非零项为
$$
 \operatorname{sgn}(\pi)\prod_{i=1}^r h_{\lambda_i-i+\pi(i)}
 \quad(\pi\in S_r).
$$
如果其中某个下标为负，则该项为零；其余项的下标均非负，且这些下标加总恰为 $\sum_i\lambda_i=n$，因为 $\sum_i\pi(i)=\sum_i i$。将零下标因子 $h_0=1$ 忽略后，每一项的无符号部分都是若干 $h_k$ 的乘积，而由式 (331.7) 和 (331.6)，它来自相应若干平凡表示的诱导乘积，即一个真正的置换表示特征标。于是 $s_\lambda$ 的逆像 $\chi^\lambda$ 是这些特征标的带符号和，确为虚特征标。

这一步没有假定 Schur 函数对应不可约表示，而只使用了 Jacobi–Trudi 行列式与平凡表示的像，因而可用作建立对应关系的起点。

## 332.3 正交归一与正维数识别不可约性

**定理。** 类函数 $\chi^\lambda$ 是 $S_n$ 的不可约特征标，且随 $\lambda\vdash n$ 遍历得到全部互不同构的不可约表示特征标。其维数为形状 $\lambda$ 的标准 Young 表数 $f^\lambda$。

**证明。** 由第 327 章 Schur 基的 Hall 正交归一性及 Frobenius 映射的等距性，
$$
 \langle\chi^\lambda,\chi^\mu\rangle_{S_n}=\delta_{\lambda\mu}.
 \tag{332.2}
$$
特别地，$\chi^\lambda$ 是范数平方为一的虚特征标。由第 332.1 节识别准则，它等于某个不可约特征标或其负号。

由式 (331.3) 及[第 328 章的幂和单格添加规则](328_murnaghan_nakayama_border_strip_rule.md)，
$$
 \chi^\lambda(\operatorname{id})
 =\langle s_\lambda,p_1^n\rangle=f^\lambda.
 \tag{332.3}
$$
最后等式的理由是，反复乘 $p_1=s_{(1)}$，每次在合法划分上添加一格、系数为正一，因此 $p_1^n$ 中 $s_\lambda$ 的系数恰为从空图生长到 $\lambda$ 的单格添加链数。这与标准 Young 表通过「记录每一步新增格的编号」一一对应。每个普通 Young 图显然至少有一张标准表（例如依次从上到下、每行从左向右填入 $1,\ldots,n$），所以 $f^\lambda>0$。真正的非零不可约特征标在恒等元素处取正维数，而其负号取负值；因此 $\chi^\lambda$ 必为正的不可约特征标，维数即 $f^\lambda$。

不同划分的特征标两两正交，故对应互不同构的表示。最后，Schur 函数组成齐次空间的基，Frobenius 映射为线性同构，所以这些 $\chi^\lambda$ 也构成整个类函数空间的一组基。若还存在其他不可约特征标，则依式 (332.1) 它将与这组基全部正交，只能为零，矛盾。因此已穷尽全部不可约特征标。证毕。

[第 149 章的钩长公式](149_standard_young_tableaux_and_hook_lengths.md)于是给其维数的显式形式
$$
 \dim V^\lambda=f^\lambda=
 \frac{n!}{\prod_{c\in\lambda}h(c)},
$$
其中 $h(c)$ 为格 $c$ 的钩长。这里从虚特征标识别真正表示的证明说明了所有划分为何自然地对应到不可约表示；具体构造具有该特征标的一份 Specht 模需要额外给出表的表示模型，本章没有假定这种构造。

## 332.4 Murnaghan–Nakayama 特征标规则及小例

Frobenius 映射及 Hall 内积对幂和的定义直接给
$$
 \chi^\lambda(\nu)=\langle s_\lambda,p_\nu\rangle.
 \tag{332.4}
$$
因此第 328 章用交替行列式证明的 Murnaghan–Nakayama 边带链式（328.6）现在确实变成对称群不可约特征标的计算规则：在循环型 $\nu=(\nu_1,\ldots,\nu_\ell)$ 上的值，用所有从空形状到 $\lambda$ 的相应长度边带链的高度符号乘积求和即可。这一步真正完成了边带展开系数与群特征标之间的识别。

例如 $S_3$ 有三个划分 $(3),(2,1),(1,1,1)$。由第 328 章计算的三个幂和展开，
$$
 \begin{aligned}
 p_1^3&=s_{(3)}+2s_{(2,1)}+s_{(1,1,1)},\\
 p_{(2,1)}&=s_{(3)}-s_{(1,1,1)},\\
 p_3&=s_{(3)}-s_{(2,1)}+s_{(1,1,1)}.
 \end{aligned}
$$
由式 (332.4)，这就逐列给出 $S_3$ 的特征标表。在循环型 $(1^3),(2,1),(3)$ 上，三个不可约特征标的取值分别为 $(1,1,1)$、$(2,0,-1)$、$(1,-1,1)$。第一行与第三行是平凡及符号表示，中间一行是二维不可约表示。

## 332.5 Young 规则与诱导分解

对 $\mu\vdash n$，记 $M^\mu$ 为从 Young 子群平凡表示诱导而得的置换表示。第 331 章给 $\operatorname{ch}(M^\mu)=h_\mu$。要获得它的不可约分解，只需在 Schur 基中展开 $h_\mu$。

**定理（Young 规则）。** 若 $K_{\lambda\mu}$ 是形状 $\lambda$、内容 $\mu$ 的半标准 Young 表数（第 156 章的 Kostka 数），则
$$
 M^\mu\cong\bigoplus_{\lambda\vdash n}
             (V^\lambda)^{\oplus K_{\lambda\mu}}.
 \tag{332.5}
$$
这里 $V^\lambda$ 表示任一具有特征标 $\chi^\lambda$ 的不可约表示。

**证明。** 在两字母表的 Cauchy 恒等式
$$
 \prod_{i,j}(1-x_i y_j)^{-1}
 =\sum_\lambda s_\lambda(X)s_\lambda(Y)
$$
的左侧对每个 $y_j$ 用完全齐次函数的生成函数展开，再取单项式 $y_1^{\mu_1}\cdots y_r^{\mu_r}$ 的系数，得到 $\prod_j h_{\mu_j}(X)=h_\mu(X)$。在右侧取同一系数，由 Schur 半标准表定义恰得到 $\sum_\lambda K_{\lambda\mu}s_\lambda(X)$。因此
$$
 h_\mu=\sum_\lambda K_{\lambda\mu}s_\lambda.
$$
应用特征映射的逆，便将 $M^\mu$ 的特征标分解为 $\sum_\lambda K_{\lambda\mu}\chi^\lambda$。根据半单性及不可约特征标的正交性，这一特征标分解唯一确定表示分解的同构类型和各重数，得到式 (332.5)。证毕。

更一般，若分别取 $S_a,S_b$ 的两个不可约表示，诱导它们的外张量积到 $S_{a+b}$，则式 (331.6) 及[Littlewood–Richardson 规则](330_littlewood_richardson_rule_by_last_wall_reflection.md)给
$$
 \operatorname{Ind}_{S_a\times S_b}^{S_{a+b}}(V^\mu\boxtimes V^\nu)
 \cong\bigoplus_\lambda(V^\lambda)^{\oplus c_{\mu\nu}^\lambda}.
 \tag{332.6}
$$
因此格词斜半标准表数恰解释这种诱导表示中每个不可约表示的重数。

## 332.6 相邻对称群的分支规则

在 $S_n$ 中把 $S_{n-1}$ 识别为固定最后一个标签的子群，即 $S_{n-1}\times S_1$。对形状 $\mu\vdash n-1$，由式 (331.6)，
$$
 \operatorname{ch}_n(\operatorname{Ind}_{S_{n-1}}^{S_n}V^\mu)
 =s_\mu s_{(1)}.
$$
由单格 Pieri 规则，乘 $s_{(1)}$ 恰给所有从 $\mu$ 加一个格所得划分，系数各为一。因此诱导表示分解为对应的不可约表示，各出现一次。

限制表示的分解由 Frobenius 互反性得到。简要证明所用的互反关系：对 $H\le G$，$H$-表示 $U$ 与 $G$-表示 $V$，任意 $G$-等变映射 $\mathbb C[G]\otimes_H U\to V$ 由其在 $1\otimes U$ 上的取值决定，这给一个 $H$-等变映射 $U\to\operatorname{Res}_H^G V$；反过来任意这样的 $H$-映射 $f$ 延拓成 $g\otimes u\mapsto gf(u)$，张量积关系恰保证良定义。这给出自然线性同构。因此两个 Hom 空间的维数相同，利用式 (332.1) 就得到诱导与限制重数互相等同。

于是相邻对称群的限制分支规则为
$$
 \operatorname{Res}_{S_{n-1}}^{S_n}V^\lambda
 \cong\bigoplus_{\mu:\ \lambda/\mu\text{ 为一格}} V^\mu.
 \tag{332.7}
$$
其中只删除使剩余图形仍为划分的角格。这个分解同样无重数。继续逐级限制时，一条分支链恰对应一张标准 Young 表；其链数也就是维数递推 $f^\lambda=\sum_\mu f^\mu$ 的表示论来源。

## 习题

<div data-mb-exercise="ch332-ex01">

从 $p_1^3,p_2p_1,p_3$ 的 Schur 展开写出 $S_3$ 的完整不可约特征标表，并用循环型共轭类大小及内积核对二维不可约特征标与平凡特征标正交。

</div>

<div data-mb-exercise="ch332-ex02">

求从 $S_2\times S_2$ 的平凡表示诱导到 $S_4$ 所得置换表示的不可约分解；利用钩长维数核对总维数与陪集个数一致。

</div>

<div data-mb-exercise="ch332-ex03">

计算 $S_5$ 不可约表示 $V^{(3,2)}$ 限制到 $S_4$ 的分解，并分别求原表示与各限制分量的维数进行核对。

</div>

<div data-mb-exercise="ch332-ex04">

求 Young 置换表示 $M^{(2,1,1)}$ 的不可约分解，并读出 Kostka 数 $K_{(3,1),(2,1,1)}$。再直接数指定形状、内容的半标准表核对该 Kostka 数。

</div>

<div data-mb-exercise="ch332-ex05">

利用边带规则计算 $S_4$ 中不可约特征标 $\chi^{(2,2)}$ 在循环型 $(1^4),(2,2),(4)$ 上的值。说明为什么不能将该表示误认为一维符号表示。

</div>
