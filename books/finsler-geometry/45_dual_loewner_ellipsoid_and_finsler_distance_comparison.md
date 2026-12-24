# 第四十五章　从最大内接椭球读出极体的最小外接椭球，再把范数距离放进同一套比较尺度

John 椭球提供一个不依赖选定坐标的范数近似；把凸体取极后，内接变为外接，最大体积也变为最小体积。这种对偶联系让切空间与余切空间的椭球选择可以同时理解。我们将用明确的立方体接触数据证明维数因子 $\sqrt d$ 的锐性，而不只把它当作证明过程中的估计常数。接着把这一线性结果逐点使用在可逆 Finsler 范数上，建立连续的椭球范数、长度距离及 Busemann–Hausdorff 和 Holmes–Thompson 密度的保守比较。这里的椭球选择是连续的，但不能仅凭这些证明就认定它关于基点光滑。

## 45.1 极体将内接和外接互换

对含零为内部点的凸体 $K$，极体定义为

$$
 K^\circ=\{\xi:\xi\cdot v\le1,\ v\in K\}.
$$

上一章假设 $K=-K$，所以 $K^\circ$ 也中心对称。极体反转包含且满足双极性 $(K^\circ)^\circ=K$。对于可逆 $T$，

$$
 (TK)^\circ=T^{-T}K^\circ,\qquad (TB)^\circ=T^{-T}B.
 \tag{45.1}
$$

确实，$\xi\in(TK)^\circ$ 当且仅当 $T^T\xi\in K^\circ$。椭球与其极体体积的乘积因此为 $\kappa_d^2$。

**定理 45.1（对称 Löwner 椭球）。** 中心对称凸体 $K$ 的最小体积外接椭球存在唯一，且

$$
 L(K)=J(K^\circ)^\circ.
 \tag{45.2}
$$

并有

$$
 d^{-1/2}L(K)\subset K\subset L(K).
 \tag{45.3}
$$

**证明。** 若外接椭球中心可任意，先将其中心移动到零点：写 $K\subset c+AB$，由 $K=-K$ 还有 $K\subset -c+AB$。对每个 $x\in K$，$x-c,x+c\in AB$，取平均知 $x\in AB$。所以中心化仍外接且体积相同。

对中心外接椭球 $E=AB$，条件 $K\subset E$ 等价于 $E^\circ\subset K^\circ$。由于极椭球体积互为倒数乘固定常数，最小化 $|E|$ 等价于最大化 $|E^\circ|$。上一章 John 椭球存在唯一，得 (45.2)，中心外接椭球唯一。如果另一个外接椭球有非零中心 $c$ 且最小体积，它的中心化必为 $L(K)$。将 $L(K)$ 线性换成 $B$ 后，由 John 接触分解应用于极体，此时存在张成空间的 $u_i\in S^{d-1}\cap K^\circ$，且 $h_{K^\circ}(u_i)=1$。因为 $K=(K^\circ)^\circ$，接触等式蕴含 $u_i\in K$（对于球面接触方向，$\pm u_i$ 也在 $K^\circ$，而支撑等式 $h_{K^\circ}(u_i)=1$ 恰是 $u_i$ 属于极体）。若 $K\subset c+B$，则 $|u_i-c|,|-u_i-c|\le1$，加两平方立即给 $2+2|c|^2\le2$，矛盾于非零中心。因此中心也唯一。

最后对 $K^\circ$ 应用 $J(K^\circ)\subset K^\circ\subset\sqrt d\,J(K^\circ)$，取极并利用 (45.2)，得到 (45.3)。证毕。

## 45.2 $\sqrt d$ 是可逆范数类的锐界

给两个对称凸体 $K,Q$，定义线性 Banach–Mazur 距离

$$
 d_{\rm BM}(K,Q)=\inf\{a\ge1:\exists\,T\in GL(d,\mathbb R),\ TQ\subset K\subset aTQ\}.
 \tag{45.4}
$$

在 $Q=B$ 时，它比较 $K$ 与任何同心椭球的最优包含比。由上一章 $\sqrt d$ 界，$d_{\rm BM}(K,B)\le\sqrt d$。

**定理 45.2（立方体与交叉多面体的精确距离）。** 记 $Q_d=[-1,1]^d$，则

$$
 d_{\rm BM}(Q_d,B)=d_{\rm BM}(Q_d^\circ,B)=\sqrt d.
 \tag{45.5}
$$

**证明。** 只需先证明立方体的下界。设有椭球 $TB\subset Q_d\subset a TB$，取正定矩阵 $S=TT^T$。内接条件等价于 $\max_{v\in TB}|v_i|=\sqrt{S_{ii}}\le1$ 对每个 $i$ 成立。因此 $\operatorname{tr}S\le d$。对每个立方体顶点 $\varepsilon\in\{-1,1\}^d$，外接条件 $\varepsilon\in aTB$ 给 $\varepsilon^TS^{-1}\varepsilon\le a^2$。将这些不等式平均，利用所有符号向量的二阶矩为单位矩阵，

$$
 2^{-d}\sum_{\varepsilon}\varepsilon^T S^{-1}\varepsilon
 =\operatorname{tr}S^{-1}\le a^2.
$$

设 $S$ 的特征值 $\lambda_i>0$，由 Cauchy–Schwarz 有
$\operatorname{tr}S^{-1}\operatorname{tr}S=(\sum_i\lambda_i^{-1})(\sum_i\lambda_i)\ge d^2$，故 $\operatorname{tr}S^{-1}\ge d$。由此 $a\ge\sqrt d$，结合单位球内接界，得第一个等式。

对任意 $K$，若 $TB\subset K\subset aTB$，取极得
$a^{-1}T^{-T}B\subset K^\circ\subset T^{-T}B$，是同样比例的椭球包含。双极性给反向比较，所以 $d_{\rm BM}(K^\circ,B)=d_{\rm BM}(K,B)$，得到第二个等式。证毕。

立方体及其极体虽不是光滑强凸的切球，但可以被中心对称光滑强凸体从几何上逼近。这里的锐性是对所有中心对称凸体所证明的精确结论；若限定更窄的光滑类别，还需明确逼近过程及距离的稳定性。

## 45.3 连续可逆 Finsler 范数的椭球场

设 $M$ 为连通 $d$ 维光滑流形，$F:TM\to[0,\infty)$ 是连续的可逆 Finsler 范数场：每点 $F_x$ 是真正的范数，$F_x(v)=F_x(-v)$。记 $K_x=\{v\in T_xM:F_x(v)\le1\}$。不必假定关于基点可微。由上章的 John 椭球唯一性和线性坐标等变性，可在每个切空间取椭球 $J_x=J(K_x)$。令 $|v|_J$ 为其给定的内积范数（$J_x$ 恰是它的单位球）。

**命题 45.3（连续性及距离比较）。** 椭球场 $J_x$ 对 $x$ 连续，对应内积是连续的。对每个 $v\in T_xM$ 有

$$
 F_x(v)\le |v|_J\le \sqrt d\,F_x(v).
 \tag{45.6}
$$

以分段 $C^1$ 曲线的两种长度取下确界所得距离分别记作 $d_F,d_J$，则

$$
 d_F(x,y)\le d_J(x,y)\le \sqrt d\,d_F(x,y).
 \tag{45.7}
$$

**证明。** 在局部坐标中取 $x_n\to x$。由于 $F_{x_n}$ 在辅助 Euclidean 单位球面上一致收敛到正的连续函数 $F_x$，存在 $\varepsilon_n\to0$（取 $0\le\varepsilon_n<1$）使 $(1-\varepsilon_n)K_x\subset K_{x_n}\subset(1+\varepsilon_n)K_x$。这是用球面方向上范数比趋于一和齐次性得到的。记 $J_{x_n}=A_nB$，$J_x=AB$，矩阵取对称正定形式。由上述包含，$A_n$ 的谱上界统一，而内接候选 $(1-\varepsilon_n)AB$ 使 $\det A_n\ge(1-\varepsilon_n)^d\det A$，故谱下界也统一正。取任何收敛子列极限 $A'$，包含关系的闭性给 $A'B\subset K_x$，行列式下界给 $\det A'\ge\det A$。由最大性和唯一性，$A'=A$。所以整个序列收敛；坐标下内积矩阵 $A_n^{-2}$ 也连续。

由 $J_x\subset K_x\subset\sqrt d\,J_x$，直接比较 Minkowski 泛函，得到 (45.6)。沿任一分段 $C^1$ 曲线逐点积分得 $F$ 长度 $\le J$ 长度 $\le\sqrt d\,F$ 长度，再对同一族连接曲线取下确界，即 (45.7)。证毕。

由此，若 $d_F$ 为完备度量，则 $d_J$ 也完备，反向也成立，因为二者 Cauchy 序列和收敛序列相同。但这不声称 $J$ 一定光滑，更不声称二者有相同测地线。若想共享联络，可另用第十五章的二次矩构造或者检查额外的平行移动假设。

## 45.4 两套 Finsler 体积与 John 体积密度

沿用[第七章](07_finsler_volume_densities_and_randers_balls.md)的密度归一化，在坐标中

$$
 \rho_{\rm BH}=\kappa_d/|K_x|,\qquad
 \rho_{\rm HT}=|K_x^\circ|/\kappa_d.
$$

以同一对互为对偶的坐标体积单位计算极体体积。John 内积的 Riemann 体积密度为 $\rho_J=\kappa_d/|J_x|=|J_x^\circ|/\kappa_d$。

**推论 45.4（逐点密度比较）。** 在上述可逆情形下，

$$
 d^{-d/2}\rho_J\le\rho_{\rm BH}\le\rho_J,\qquad
 d^{-d/2}\rho_J\le\rho_{\rm HT}\le\rho_J.
 \tag{45.8}
$$

**证明。** 由 $J_x\subset K_x\subset\sqrt d\,J_x$ 得 $|J_x|\le |K_x|\le d^{d/2}|J_x|$。将 $\kappa_d$ 除以该式即为 BH 比较。取极得到 $d^{-1/2}J_x^\circ\subset K_x^\circ\subset J_x^\circ$，体积同倍缩放再除以 $\kappa_d$ 即为 HT 比较。证毕。

对应的测度不等式可对任意可测集合积分。若 $K_x$ 恰为椭球，则三种密度相同。一般情形这组保守的共同上下界不等同于 BH 与 HT 之间更锐的体积积定理，也不意味着两种 Finsler 密度一定相等。

以立方体 $K=Q_d$ 为例，它的极体是坐标交叉多面体 $\sum_i|\xi_i|\le1$，体积为 $2^d/d!$（每个象限是坐标单纯形，且边界体积零）。标准坐标中 $J(K)=B$，故 $\rho_J=1$、$\rho_{\rm BH}=\kappa_d/2^d$、$\rho_{\rm HT}=2^d/(d!\kappa_d)$。这两种密度虽然不同，却都满足 (45.8)，表现出切体和极体各自的体积信息。

## 习题

<div data-mb-exercise="ch45-ex01">

**练习 45.1。** 对立方体 $Q_d$，求 $J(Q_d^\circ)$ 和 $L(Q_d)$。提示：先用交叉多面体包含的欧氏球半径及符号向量支持方向构造接触分解。

</div>

<div data-mb-exercise="ch45-ex02">

**练习 45.2。** 证明任意以原点为中心的椭球的体积与其极体体积之积为 $\kappa_d^2$。若 $K$ 本身是中心椭球，求 $J(K),L(K)$ 以及 $d_{\rm BM}(K,B)$。

</div>

<div data-mb-exercise="ch45-ex03">

**练习 45.3。** 对平面范数 $F(x_1,x_2)=\max(|x_1|,|x_2|)$，求 $|x|_J$，并给出在哪些非零方向 (45.6) 的两个端点可达。顺便计算其 BH、HT 和 John 密度。

</div>

<div data-mb-exercise="ch45-ex04">

**练习 45.4。** 若连通流形上的两个距离满足 (45.7)，证明二者具有同一拓扑且完备性等价。是否可以从比较推出每条最短曲线相同？

</div>

<div data-mb-exercise="ch45-ex05">

**练习 45.5。** 若所有切球 $K_x$ 在两个固定坐标图交叠区内通过坐标变换的线性导数相互对应，说明 John 椭球如何随坐标改变，以及 (45.8) 的三个密度为何以相同的密度变换律改变。

</div>
