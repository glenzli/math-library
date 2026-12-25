# 第六十二章　Chern–Weil 形式：为什么高阶曲率能留下度量无关的类

第一 Chern 形式只看曲率的迹，因此有时曲率明明不为零，迹却什么也看不出来。若改看曲率矩阵的平方和更高次幂，要先处理两件事：这些式子要在换标架后保持不变，也要在换联络后留下同一个上同调类。第一件事交给行列式和迹；第二件事的关键是沿两份联络之间的路径微分，此时变化量恰好是一个外微分。

## 62.1　确定要取的曲率多项式

设 $Y$ 为复流形，$E\to Y$ 是秩 $r\ge1$ 的全纯向量丛。先允许任意光滑复联络 $\nabla$，在任一光滑标架写成 $d+A$，曲率为 $R=dA+A\wedge A$。取
$$
             B=\frac{i}{2\pi}R,\qquad
             \det(I+tB)=\sum_{j=0}^{r} t^j c_j(\nabla).
\tag{62.1}
$$
$t$ 是形式变量；$B$ 的元素是二形式，彼此按楔积交换，故行列式可在交换的偶次微分形式环内定义。$c_j$ 是 $2j$ 形式，$c_0=1$，约定 $j>r$ 时 $c_j=0$。换标架将 $B$ 共轭，行列式不变，所以各 $c_j$ 都是全局形式。特别地 $c_1=\operatorname{tr}B$，在 Chern 联络下回到[第六十一章](61_chern_connections_and_projective_first_curvature.md)。

记 $p_j=\operatorname{tr}(B^j)$。要从 $p_j$ 恢复 $c_j$，只需将行列式对形式变量微分。因 $\det(I+tB)$ 的常数项为 $1$，可形式地取倒数与对数；行列式微分与几何级数给
$$
     \frac{d}{dt}\log\det(I+tB)
          =\operatorname{tr}\big((I+tB)^{-1}B\big)
          =\sum_{j\ge1}(-1)^{j-1}p_j t^{j-1}.
\tag{62.2}
$$
故各 $c_j$ 是这些迹的通用多项式。例如 $c_2=(p_1^2-p_2)/2$，曲率即使迹为零，$c_2$ 仍可能读取另一个信息。

## 62.2　Bianchi 恒等式使这些形式闭合

对矩阵值齐次 $k$ 形式 $T$，令
$d_A T=dT+A\wedge T-(-1)^k T\wedge A$，这是 End$(E)$ 丛上的协变外微分。它遵守带次数符号的乘积法则，可将定义代入并抵消插在两因子之间的两项 $A$ 验证。由 $d(A\wedge A)=dA\wedge A-A\wedge dA$，得到
$$
                    d_A R=dR+A\wedge R-R\wedge A=0.
\tag{62.3}
$$
因此 $d_A R^j=0$。取迹时，矩阵形式可循环换位，只需带上形式次数的交换符号：
$\operatorname{tr}(P\wedge Q)=(-1)^{ab}\operatorname{tr}(Q\wedge P)$
对齐次 $a,b$ 形式成立，因为可对相同的矩阵指标逐项换位。因此 $\operatorname{tr}(d_A T)=d\operatorname{tr}T$，给 $dp_j=0$。最后 (62.2) 使 $d c_j=0$。

当 $\nabla$ 是 Hermitian 度量的 Chern 联络时，这些形式是实的，且 $c_j$ 具有型 $(j,j)$。类型由 $R$ 的 $(1,1)$ 型立刻得到。为核对实性，可临时用光滑酉标架，在其中 $A^*=-A$，故
$R^*=dA^*-A^*\wedge A^*=-R$；
这里形式矩阵转置会倒置两个一形式的顺序，因此出现负号。于是 $B^*=B$，在交换的偶次形式环内转置不改行列式，取复共轭便不改 $\det(I+tB)$ 的各个系数。

## 62.3　沿联络路径求导：变化是恰当形式

取同一丛上的两份光滑复联络 $\nabla_0,\nabla_1$。它们的差是全局的 End$(E)$-值一形式 $K$。沿 $\nabla_s=\nabla_0+sK$（$0\le s\le1$）的路径，局部 $\dot A_s=K$，直接微分给
$$
                     \dot R_s=dK+A_s\wedge K+K\wedge A_s=d_{A_s}K .
$$
曲率是偶次，取迹后由循环换位可将每次微分得到的 $j$ 项合在一起；再利用 Bianchi 恒等式，有
$$
       \frac{d}{ds}\operatorname{tr}(R_s^j)
          =j\,\operatorname{tr}((d_{A_s}K)\wedge R_s^{j-1})
          =j\,d\,\operatorname{tr}(K\wedge R_s^{j-1}).
\tag{62.4}
$$
右边取迹前的表达按标架共轭，因此迹是全局形式。沿 $s$ 积分就证明 $p_j(\nabla_1)-p_j(\nabla_0)$ 恰当（补上归一因子 $(i/2\pi)^j$）。而 $c_j$ 由 (62.2) 用闭的 $p_j$ 表成多项式，闭形式的乘积在 de Rham 上同调上只依赖各个类：一个因子改变 $d\eta$，乘上其他闭因子后仍是外微分。故 $c_j(E)=[c_j(\nabla)]$ 不依赖联络；对于实的 Chern 形式，可在实 de Rham 中理解，因为若实形式有复原形式，取原形式实部即可。这里把 $c_j(E)$ 定义为 de Rham 类，并未据此证明它们的积分整性。

有一个立即可用的推论。记 $c(E)=1+c_1(E)+\cdots+c_r(E)$。若 $0\to E'\to E\to E''\to0$ 是全纯向量丛短正合列，任取光滑 Hermitian 度量，$E'$ 的正交补随点光滑，且通过商映射与 $E''$ 光滑同构。因此可在这个光滑分裂上取两份联络的直和，曲率块对角，(62.1) 的行列式相乘。联络无关性给 **Whitney 乘积公式**
$$
                               c(E)=c(E')\,c(E'').
\tag{62.5}
$$
它对类成立，不要求选择的原始度量给出逐点相同的形式，也不需要短正合列全纯分裂。

## 习题

<div data-mb-exercise="ch62-ex01">

**练习 62.1。** 用 (62.2) 计算 $c_2,c_3$ 关于 $p_1,p_2,p_3$ 的表达式。若 $B=\operatorname{diag}(\beta_1,\beta_2)$ 为秩二情形，验证公式给 $c_2=\beta_1\wedge\beta_2$ 和 $c_3=0$。

</div>

<div data-mb-exercise="ch62-ex02">

**练习 62.2。** 从 $R=dA+A\wedge A$ 直接展开 $d_A R$。再对矩阵值一形式 $K$ 验证 $d\operatorname{tr}(K\wedge R)=\operatorname{tr}((d_A K)\wedge R)$，明确指出哪个符号会因一形式的次数而出现。

</div>

<div data-mb-exercise="ch62-ex03">

**练习 62.3。** 在 $\mathbb P^2$ 上用标准线丛度量求 $E=\mathcal O(a)\oplus\mathcal O(b)$ 的 $c_1(\nabla)$、$c_2(\nabla)$ 及 $\int_{\mathbb P^2}c_2(\nabla)$，其中 $a,b$ 可以是任意整数。

</div>

<div data-mb-exercise="ch62-ex04">

**练习 62.4。** 在平凡复线丛上取 $\nabla_s=d+s i\alpha$，其中 $\alpha$ 为全局实一形式。用 (62.4) 给出 $p_2(\nabla_1)-p_2(\nabla_0)$ 的显式原形式。为何这并不与复线丛的 $c_2=0$ 矛盾？

</div>

<div data-mb-exercise="ch62-ex05">

**练习 62.5。** 在 $\mathbb C^2$ 上取平凡短正合列 $0\to\mathcal O\to\mathcal O^{\oplus2}\to\mathcal O\to0$。给两端常值度量，中项取 $\operatorname{diag}(e^{|z_1|^2},e^{|z_2|^2})$。比较中项 $c_2(\nabla)$ 与两端第一 Chern 形式之积；验证这一例中它们的差确实恰当。

</div>

[本章习题解答](SOLUTIONS.md#第六十二章)
