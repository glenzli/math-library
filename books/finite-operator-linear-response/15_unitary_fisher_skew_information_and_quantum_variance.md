# 第十五章　哪些涨落真的能读出一次微小旋转

即使一个观测量与当前状态交换，测它仍可能得到不同的数，因而方差不为零。但用它来生成一次酉旋转，状态反而完全不动。这个例子说明，普通涨落包含一部分不能用来辨认旋转的变化。本章在同一个状态特征基里比较三种读数：扣掉热态静态响应后的方差、由平方根交换子得到的偏信息，以及真正能被最优测量看见的旋转信息。它们排成一条不等式，但并不是同一个量的三个名字。

## 15.1 从酉扰动读出旋转 Fisher 信息

设 $\rho>0$ 是有限维迹一态，$A=A^*$，考虑
$$
\rho_\theta=e^{-i\theta A}\rho\,e^{i\theta A}.
$$
记 $\mathcal F_\rho(A)$ 为第十四章定义的量子 Fisher 信息 $\mathcal I_\rho(X)$，其中此处 $X=\dot\rho_0=-i[A,\rho]$。另设 $A^\circ=A-\operatorname{Tr}(\rho A)I$、$\operatorname{Var}_\rho(A)=\operatorname{Tr}(\rho(A^\circ)^2)$。加或减标量只给酉元乘上全局相位，不改变态的旋转，故三个比较量均不应依赖 $A$ 的标量部分。

**引理 15.1（旋转方向的谱元读数）。** 若 $\rho$ 的特征值是 $p_i>0$，则
$$
\frac{\mathcal F_\rho(A)}4
=\frac12\sum_{i,j}\frac{(p_i-p_j)^2}{p_i+p_j}|A_{ij}|^2
\le \operatorname{Var}_\rho(A).
\tag{15.1}
$$
旋转信息为零，恰当 $A$ 与 $\rho$ 交换。

**证明。** 在 $\rho$ 的特征基上，$X_{ij}=i(p_i-p_j)A_{ij}$，代入式（14.1）后除以四给出所求和式。若 $p_i=p_j$，相应项自然为零，不要求 $A_{ij}=0$。所以信息为零，当且仅当 $A$ 不连接不同特征值的各块，这正是交换条件。对方差用第二章的算术平均写法
$$
\operatorname{Var}_\rho(A)=\sum_{i,j}\frac{p_i+p_j}{2}|A^\circ_{ij}|^2.
$$
对角线项在旋转信息中为零，而非对角项中 $A^\circ_{ij}=A_{ij}$。逐项用 $(p_i-p_j)^2\le(p_i+p_j)^2$ 就得到上界。

这里 $\mathcal F/4$ 的用意是与方差的归一化对齐；本文选定的参数化是 $e^{-i\theta A}$，若改为 $e^{-i\theta A/2}$，状态切向量减半，Fisher 信息自然变成原来的四分之一。

## 15.2 平方根交换子在两种平均之间

定义 Wigner–Yanase 偏信息，以及扣掉静态配对的量子方差：
$$
\begin{aligned}
I_{\rm WY}(\rho,A)&=-\tfrac12\operatorname{Tr}[\rho^{1/2},A]^2,\\
Q_{\rm KM}(\rho,A)&=\operatorname{Var}_\rho(A)-
          \operatorname{Tr}\bigl(A^\circ\Omega_\rho(A^\circ)\bigr),
\end{aligned}
$$
其中 $\Omega_\rho$ 是第二章的 Kubo–Mori 算子。前一项用交换子直接去掉与态相容的部分；后一项把普通方差与 Gibbs 指数扰动的静态响应比较。两者的定义首先不同，下面再辨明大小。

**定理 15.2（四种涨落与信息的次序）。** 对有限正定态和自伴 $A$，
$$
0\le Q_{\rm KM}(\rho,A)\le I_{\rm WY}(\rho,A)
\le \frac{\mathcal F_\rho(A)}4\le\operatorname{Var}_\rho(A),
\qquad
\frac{\mathcal F_\rho(A)}4\le 2 I_{\rm WY}(\rho,A).
\tag{15.2}
$$
若 $[A,\rho]\ne0$，前三种正量有 $0<Q_{\rm KM}<I_{\rm WY}<\mathcal F_\rho(A)/4$，而最后两个关于 $\mathcal F_\rho(A)/4$ 的上界也严格。若交换，前三种量全为零，普通方差仍可为正。

**证明。** 先展开平方根交换子。由于它是反自伴的，偏信息是其 Hilbert–Schmidt 范数平方的一半，即
$$
I_{\rm WY}=\tfrac12\sum_{i,j}(\sqrt{p_i}-\sqrt{p_j})^2|A_{ij}|^2
=\sum_{i,j}\left(\tfrac{p_i+p_j}{2}-\sqrt{p_i p_j}\right)|A^\circ_{ij}|^2.
$$
式（2.5）则给 $Q_{\rm KM}$ 的相应系数为 $(p_i+p_j)/2-\ell(p_i,p_j)$。第二章已证对数平均不大于算术平均。它也不小于几何平均：对每个 $t$，
$$
\tfrac12(p_i^{\,t}p_j^{1-t}+p_i^{\,1-t}p_j^{t})\ge\sqrt{p_i p_j},
$$
沿 $[0,1]$ 积分。若 $p_i\ne p_j$，两种平均界都严格，因为对应的逐点等号不在整段成立。于是前两个不等式成立，并在有不同谱块耦合时严格。

对 $p_i\ne p_j$，式（15.1）的矩阵元系数与偏信息系数之比为
$$
\frac{(\sqrt{p_i}+\sqrt{p_j})^2}{p_i+p_j}
=1+\frac{2\sqrt{p_ip_j}}{p_i+p_j}.
$$
它在正且不同的特征值处严格介于一与二之间；相等特征值的两个原系数都为零，无须取比。求和得到两条和偏信息有关的信息界，严格性也随之成立。方差上界已在引理 15.1 中证明；正定条件下，不同特征值的非零矩阵元处 $(p_i-p_j)^2<(p_i+p_j)^2$，因此不交换时严格。交换时两种“减去平均”的谱元系数与旋转信息全为零，但对角或等谱块内的普通方差不一定消失。

## 15.3 为什么静态曲率和旋转信息可以差很大

以 $A$ 为同一个观测方向，沿 Gibbs 指数参数变化 $e^{\log\rho+\theta A}/\operatorname{Tr}(e^{\log\rho+\theta A})$，配分函数的 Hessian 在零点是 $\operatorname{Tr}(A^\circ\Omega_\rho(A^\circ))$；沿酉轨道变化时，特征值却完全不变，只转动相对本征方向。故式（15.2）中的量并非对同一个实验作了不同的归一化，而是在问状态的不同变化。

**例 15.3（一个横向二能级例子）。** 令 $\rho=\operatorname{diag}((1+r)/2,(1-r)/2)$，$0<r<1$，取 $A=\sigma_x$。则 $A^\circ=A$、$A^2=I$，方差为一。在这个基中只有两处非对角元为一，故
$$
Q_{\rm KM}=1-\frac{r}{\operatorname{artanh}r},\qquad
I_{\rm WY}=1-\sqrt{1-r^2},\qquad
\frac{\mathcal F_\rho(A)}4=r^2 .
$$
第一式用 $2\ell((1+r)/2,(1-r)/2)=r/\operatorname{artanh}r$，后两式由谱元公式立即计算。当 $r$ 小，普通方差仍是 $1$，而三种不交换的读数都是 $O(r^2)$；状态接近均匀态时，旋转几乎不能留下可辨别的改变。

## 习题

[本章习题解答](SOLUTIONS.md#第十五章)

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 在例 15.3 中算出 $r\downarrow0$ 时 $Q_{\rm KM},I_{\rm WY},\mathcal F_\rho(A)/4$ 的二阶展开首项，并求 $r\uparrow1$ 时三者的极限。解释为什么接近均匀态与接近纯态给出不同倍数。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 取 $\rho=\operatorname{diag}(1/2,1/4,1/4)$。让 $A$ 只在第 $2,3$ 两个下标间具有非零元 $A_{23}=A_{32}=1$。求普通方差与三种非交换读数。再构造一个只连接第 $1,2$ 下标且具有同方差的自伴观测量，求其旋转 Fisher 信息。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 对两态 $\rho,\sigma$ 与两观测量 $A,B$，设总态为 $\rho\otimes\sigma$、生成元为 $A\otimes I+I\otimes B$。证明普通方差、$Q_{\rm KM}$、$I_{\rm WY}$ 和 $\mathcal F/4$ 各自都是两部分读数的和。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 取 $\rho=\operatorname{diag}(2/3,1/3)$、$A=\sigma_x$。求静态 Gibbs Hessian、普通方差、量子方差、偏信息和酉旋转 Fisher 信息，核对式（15.2）的次序。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 在正定态范围内，证明 $\mathcal F_\rho(A)/4\le 2I_{\rm WY}$ 的常数不能统一减小，且 $I_{\rm WY}\le\mathcal F_\rho(A)/4$ 的系数一不能统一增大。可以用例 15.3 的状态族，但必须取不交换且信息非零的状态。

</div>
