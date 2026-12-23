# 第二十二章　同一条旧形式升到素数级以后，局部二次式还在吗

把一级特征形式 $f(z)$ 放到较小的群上，原来的变换律仍成立。不过在素数级还出现一份 $f(pz)$：它的两个尖点的展开，与第一份恰有不同的步长。过去写进 Euler 因子的二次多项式，现在能作为一个真正的二阶算子矩阵重新读出来，而不必从递推式猜。例如在级别二，一级判别式的首项仍是 $q$，把变量换成 $2z$ 后首项却从 $q^2$ 开始；两份形式怎样被同一个算子混合，下面会算出完整答案。

## 22.1　两种放置方式都要检查两个尖点

令 $p$ 为素数、$k$ 为偶数，记 $\beta=\operatorname{diag}(p,1)$。沿用[上一章](21_prime_level_cusps_and_widths.md)的 $q=e^{2\pi iz}$ 与 $q_0=e^{2\pi iz/p}$，以及 [第十三章](13_hecke_operators_and_coefficients.md)的原始算子 $|_k$。对 $f\in S_k(\Gamma)$，定义 $V_pf(z)=f(pz)$。

**命题 22.1。** 两个映射 $f\mapsto f$、$f\mapsto V_pf$ 均把 $S_k(\Gamma)$ 送入 $S_k(\Gamma_0(p))$。若 $f\ne0$，这两份像 $f,V_pf$ 线性独立。

**证明。** 第一种放置方式的变换律直接继承，且 $f|_k S=f$，其 $q_0$ 展开就是把原来的 $q$ 换成 $q_0^p$，仍没有常数项。第二种放置方式，对于 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma_0(p)$，有
$$
\beta\gamma\beta^{-1}=\begin{pmatrix}a&pb\\c/p&d\end{pmatrix}\in\Gamma.
$$
所以 $f|_k\beta$ 在 $\Gamma_0(p)$ 下不变，且 $f|_k\beta=V_pf$。在 $\infty$ 的展开为 $\sum_{n\ge1} a_n q^{pn}$。在 $0$ 处，
$$
(V_pf)|_k S(z)=z^{-k}f(-p/z)=p^{-k} f(z/p),
\tag{22.1}
$$
因为 $-p/z=-1/(z/p)$。它有 $q_0$ 的正次展开。这样两个尖点都通过检查。若原形式在 $\infty$ 的首个非零次数为 $m\ge1$，第二份形式的首个非零次数为 $pm$，两种次数不同，给出线性独立。

## 22.2　级别素因子处的 $U_p$ 怎样作用

**定义 22.2。** 在素数级上令
$$
U_pg(z)=\frac1p\sum_{b=0}^{p-1}g\bigl((z+b)/p\bigr)
=p^{k-1}\sum_{b=0}^{p-1} g|_k A_b(z),\qquad
A_b=\begin{pmatrix}1&b\\0&p\end{pmatrix}.
\tag{22.2}
$$
在 $\infty$ 处，$g=\sum_{n\ge1}b_n q^n$ 的展开经 (22.2) 变为 $\sum_{n\ge1}b_{pn}q^n$，因为取 $p$ 次单位根上的平均只保留能被 $p$ 整除的指标。这正是第十三章形式级数算子 $U_p$ 的对应公式；但要让它成为素数级尖点形式的算子，还需检查变换律和另一个尖点。

**命题 22.3。** $U_p$ 保持 $S_k(\Gamma_0(p))$。

**证明。** 对 $\gamma=\begin{pmatrix}a&u\\c&d\end{pmatrix}\in\Gamma_0(p)$，选 $j$ 为满足
$$
j\equiv a^{-1}(u+bd)\pmod p,\qquad 0\le j<p
$$
的整数。这里 $a$、$d$ 在模 $p$ 下都可逆。直接计算
$$
A_b\gamma A_j^{-1}
=\begin{pmatrix}
a+bc & (u+bd-(a+bc)j)/p\\
pc & d-cj
\end{pmatrix}
\in\Gamma_0(p).
$$
所以 $(g|_k A_b)|_k\gamma=g|_k A_j$。因 $j$ 随 $b$ 遍历所有剩余类，(22.2) 的和不变。它显然在半平面全纯，而 $\infty$ 处的展开没有常数项。

接着在 $0$ 处分析 $A_b S$。当 $b=0$，有 $A_0 S=S\beta$，故这里的项为 $(g|_k S)(pz)$，在虚部增大时指数衰减。对 $b\ne0$，选整数 $d_b,r_b$ 使 $b d_b-p r_b=1$，则
$$
\gamma_b=\begin{pmatrix}b&r_b\\p&d_b\end{pmatrix}\in\Gamma_0(p),
\qquad
\gamma_b^{-1}A_b S=\begin{pmatrix}1&-d_b\\0&p\end{pmatrix}.
$$
于是 $g|_k A_bS=p^{-k}g((z-d_b)/p)$，仍在虚部增大时指数衰减。和式已知在素数级群下不变，搬回 $\infty$ 后有周期 $p$，故这些衰减估计说明其 $q_0$ 展开全纯且无常数项。两类尖点都已检查，命题成立。

## 22.3　同一条旧特征形式里的两阶算子

令 $f$ 为一级的归一化 Hecke 尖点特征形式，$T_pf=a_p f$。将 $f,V_pf$ 的线性张成记为 $W_f$。它是该特征形式在级别 $p$ 上贡献的一块**旧空间**，并不声称整份级别 $p$ 的空间都由一级形式生成。

第十三章的系数公式给 $T_pf=U_pf+p^{k-1}V_pf$，而 $U_pV_pf=f$ 由取系数可直接核对。于是
$$
[U_p]_{(f,V_pf)}
=\begin{pmatrix}a_p&1\\-p^{k-1}&0\end{pmatrix}.
\tag{22.3}
$$
它的特征多项式是 $X^2-a_pX+p^{k-1}$，正好与第十四章二次 Euler 分母互为反序：
$$
\det(I-Y[U_p])=1-a_pY+p^{k-1}Y^2.
$$
这里 $X$ 是特征值变量，$Y$ 是 Euler 因子变量。与先前的伴随矩阵描述不同，(22.3) 是一个实际作用在适当级别的旧空间上的算子。如果两根为 $\xi,\eta$，则 $f-\eta V_pf$ 是特征值 $\xi$ 的归一化形式，因为 $\xi+\eta=a_p$、$\xi\eta=p^{k-1}$。两根不同时可分别得到两条特征线，这就是这里的素数稳定化；它们还源于一级的同一个 $f$，不能自动当作新的特征形式。

还有一个交换两个尖点的算子。设
$$
W_p=\begin{pmatrix}0&-1\\p&0\end{pmatrix}
$$
并使用[第十九章](19_petersson_inner_product_and_self_adjoint_hecke.md)的含行列式因子的 $\|_k$。$W_p\gamma W_p^{-1}=\begin{pmatrix}d&-c/p\\-pb&a\end{pmatrix}$，故它将群共轭到本身；且 $W_p$ 与 $S\beta$ 相同。对于一般级别 $p$ 形式 $g$，有
$$
(g\|_k W_p)(z)=p^{k/2}(g|_k S)(pz),\qquad
(g\|_k W_p)|_k S(z)=p^{-k/2}g(z/p).
$$
即两边的尖点条件互换。又 $W_p^2=-pI$ 在偶权的 $\|_k$ 下作用为恒等，这个 Fricke 算子是对合。在 $W_f$ 中，它具体将 $f$ 送到 $p^{k/2}V_pf$，将 $V_pf$ 送回 $p^{-k/2}f$，所以两条 Fricke 特征线是 $f\pm p^{k/2}V_pf$。

要区别这两种操作：Fricke 把尖点互换，$U_p$ 则挑出 Fourier 系数的一部分。$U_p$ 在级别素因子处不必自伴，例如 $\Delta$ 升到级别二后，(22.3) 中 $a_2=-24$、$2^{k-1}=2048$，特征多项式的判别式为负。这是因为第十九章的伴随性结论要核对双陪集在取伴随后是否仍为原来的和；它并没有说每个级别上的每种系数抽取算子都自伴。

对照资料：[Don Zagier 的模形式讲义，关于较高级别与旧形式的讨论](https://www.its.caltech.edu/~matilde/Zagier123ModularForms.pdf#page=33)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 令 $p=3$，在两个尖点坐标中写出 $V_3\Delta$ 的前两个非零项；它在两个尖点各有几重零？

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 取 $p=5$ 与 $\gamma=\begin{pmatrix}2&1\\5&3\end{pmatrix}$，求 $b\mapsto j$ 在式 (22.2) 换陪集时的置换。选 $b=1$ 直接算 $A_b\gamma A_j^{-1}$，检查它属于 $\Gamma_0(5)$。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 对 $\Delta$ 的级别二旧空间，求 $U_2$ 的两个特征值与归一化特征形式。说明为什么这也排除了 $U_2$ 对任何在该二维空间上正定的 Hermite 内积自伴。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 在 $(f,V_pf)$ 基下写出 Fricke 矩阵，求出特征值为 $-1$ 的向量，验证它的第一个 $q$ 系数仍为一。它在尖点 $0$ 的展开的首项是什么？

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 若 (22.3) 的两个根碰巧相同，推导 $U_p$ 在 $W_f$ 上的特征线数及矩阵是否能对角化。只分析这个条件，并不要求找出它发生的实际级别和权。

</div>
