# 习题解答

## 第一章　把短段积分缝成一条路径

<div data-mb-solution="rough-sol-01-01" data-mb-for="rough-01-01">

**1.1　单调路径的局部变差。** 对分割上的每一项，$\Delta_i=t_{i+1}^a-t_i^a\ge0$。若 $s<t$，则 $0\le\Delta_i\le S=\sum_j\Delta_j=t^a-s^a$。因此 $\sum_i\Delta_i^p\le S^{p-1}\sum_i\Delta_i=S^p$。仅取两个端点为分割时取等号。加上 $s=t$ 的约定，得到 $V_p(X;[s,t])=t^a-s^a$。整个区间上 $V_1(X;[0,1])=1$ 对所有 $a$ 都成立。若指定 $\eta>0$，可取 $0<a<\min(\eta,1)$，此时 $\lvert X_h-X_0\rvert/h^\eta=h^{a-\eta}$ 在 $h\downarrow0$ 时无界。

</div>

<div data-mb-solution="rough-sol-01-02" data-mb-for="rough-01-02">

**1.2　Hölder 路径的无限总变差。** 写 $\ell_n=u_n-u_{n-1}=1/(n(n+1))$。第 $n$ 个三角形内的绝对斜率为 $2/\sqrt{\ell_n}$。若 $s,t$ 在同一三角形内，$\lvert X_t-X_s\rvert\le2(t-s)/\sqrt{\ell_n}\le2\sqrt{t-s}$，包括跨过中点的情况。若在不同三角形内，用 $s$ 所在三角形的右端点和 $t$ 所在三角形的左端点分别估计 $\lvert X_s\rvert,\lvert X_t\rvert$。两个端点都在 $[s,t]$，所以绝对差至多为 $4\sqrt{t-s}$。若 $t=1$，只有 $s$ 所在三角形需要这个估计。由于峰高 $\sqrt{\ell_n}\to0$，取值在累积极限 $1$ 处连续，且全程 Hölder 半范数有限。

把前 $N$ 个三角形的顶点都列入分割，再加入 $1$，所得变差和为 $2\sum_{n=1}^N\sqrt{\ell_n}$。因为 $\sqrt{\ell_n}\ge1/(n+1)$，这些和无界。

</div>

<div data-mb-solution="rough-sol-01-03" data-mb-for="rough-01-03">

**1.3　删点之后留下什么。** 用 $h_1=u-s$、$h_2=t-u$。线性部分的缺陷为 $-h_1h_2$，二次部分的缺陷为 $2h_1h_2$，所以 $\delta A_{s,u,t}=h_1h_2$。由 $4h_1h_2\le(h_1+h_2)^2$，可取 $\theta=2$、$M=1/4$。

恒等式

$$
A_{s,t}=\frac{t^2-s^2}{2}+\frac{(t-s)^2}{2}
$$

把分割和分成一个望远镜和与 $\tfrac12\sum_i(t_{i+1}-t_i)^2$。二次项至多为 $\tfrac12(t-s)|P|$，故沿任意趋细分割都有 $I_{s,t}=(t^2-s^2)/2$，余项恰为 $-\tfrac12(t-s)^2$。

</div>

<div data-mb-solution="rough-sol-01-04" data-mb-for="rough-01-04">

**1.4　Young 链式法则。** 取包含 $X([0,T])$ 的紧区间，记 $F''$ 的绝对值在此区间的上界为 $M$。由中值定理，$F'(X)$ 为 $\alpha$-Hölder，所以可以用定理 1.3。Taylor 公式给出

$$
|F(X_v)-F(X_u)-F'(X_u)X_{u,v}|
\le \tfrac12 M[X]_{\alpha;[s,t]}^2(v-u)^{2\alpha}.
$$

在分割上对左侧各项对应的余项求和，得到不超过 $\tfrac12 M[X]_{\alpha;[s,t]}^2(t-s)|P|^{2\alpha-1}$ 的累积误差。因为 $2\alpha>1$，极限将 Young 和式与 $F(X_t)-F(X_s)$ 等同。取 $F(x)=\sin x$、$X_t=t^{3/4}$，答案为 $\sin 1$。

</div>

<div data-mb-solution="rough-sol-01-05" data-mb-for="rough-01-05">

**1.5　同时扰动驱动和被积路径。** 设 $J=[s,t]$、$h=t-s$、$\theta=\alpha+\beta$，并记 $\Delta X=X-\widetilde X$、$\Delta Y=Y-\widetilde Y$。Young 积分在两个变量中分别线性，因为有限分割和有相同线性且各项都收敛。故积分差为

$$
\int_s^t \Delta Y_r\,\mathrm dX_r
+\int_s^t\widetilde Y_r\,\mathrm d(\Delta X)_r .
$$

在 $J$ 上取半范数和上确界范数，定理 1.3 把差的范数控制在

$$
\begin{aligned}
&h^\alpha\left(\|\Delta Y\|_{\infty;J}[X]_{\alpha;J}
+\|\widetilde Y\|_{\infty;J}[\Delta X]_{\alpha;J}\right)\\
&\quad+C_\theta h^\theta\left(
[\Delta Y]_{\beta;J}[X]_{\alpha;J}
+[\widetilde Y]_{\beta;J}[\Delta X]_{\alpha;J}\right).
\end{aligned}
$$

若 $(X^n,Y^n)$ 分别以 $[X^n-X]_\alpha\to0$、$[Y^n-Y]_\beta\to0$、$\|Y^n-Y\|_\infty\to0$ 逼近固定的 $(X,Y)$，全区间上的 $[X^n]_\alpha$ 一致有界。将上式用于积分 $\int_0^t$，以 $T$ 代替 $h$，得到对所有 $t$ 同时趋零的上界。一阶驱动的起点无需收敛，因为积分和只读取它的增量。

</div>

## 第二章　闭环归零以后留下的二阶增量

<div data-mb-solution="rough-sol-02-01" data-mb-for="rough-02-01">

**2.1　同位移的两条折线。** 两条线段自身都贡献 $\frac12(a\otimes a+b\otimes b)$，所以列向量表示中由 Chen 关系得到

$$
\begin{aligned}
\mathbb X_{a,b}
&=\tfrac12(aa^{\mathsf T}+bb^{\mathsf T})+ab^{\mathsf T}
=\begin{pmatrix}1/2&5/2\\-1/2&2\end{pmatrix},\\
\mathbb X_{b,a}
&=\tfrac12(aa^{\mathsf T}+bb^{\mathsf T})+ba^{\mathsf T}
=\begin{pmatrix}1/2&-1/2\\5/2&2\end{pmatrix}.
\end{aligned}
$$

这里下标 $(a,b)$ 和 $(b,a)$ 标示两种行走顺序。两者都具有对称部分 $\tfrac12(a+b)(a+b)^{\mathsf T}=\begin{pmatrix}1/2&1\\1&2\end{pmatrix}$。前者减后者得到 $\begin{pmatrix}0&3\\-3&0\end{pmatrix}$，仅留下反对称张量。

</div>

<div data-mb-solution="rough-sol-02-02" data-mb-for="rough-02-02">

**2.2　沿原路返回。** 写 $a=X_T-X_0$、$A=\mathbb X_{0,T}$。倒行路径的一阶总增量是 $-a$。逐段换元 $u=T-r$，利用 $\widetilde X_0=X_T$，得到

$$
\begin{aligned}
\widetilde{\mathbb X}_{0,T}
&=-\int_0^T(X_u-X_T)\otimes \dot X_u\,\mathrm du\\
&=-A+a\otimes a .
\end{aligned}
$$

拼接后的一阶增量是 $a-a=0$。由 Chen 关系，二阶增量为 $A+(-A+a\otimes a)+a\otimes(-a)=0$。所以倒行恰给出原提升在拼接乘法下的逆元。

</div>

<div data-mb-solution="rough-sol-02-03" data-mb-for="rough-02-03">

**2.3　短段的弧长界。** 由微积分基本定理，对每个小段 $[u,v]$ 都有 $\|X_{u,v}\|\le\int_u^v\|\dot X_r\|\,\mathrm dr$。求和再取上确界即得 $V_1$ 的上界。反向取包含所有分段点的一列趋细分割。在一个连续可微的分段里，以该小段的左端导数 $w$ 作比较。若 $\omega(\delta)$ 是所有分段上导数模连续性的最大值，则

$$
\begin{aligned}
\|X_{u,v}-(v-u)w\|&\le(v-u)\omega(|P|),\\
\left|\int_u^v\|\dot X_r\|\,\mathrm dr-(v-u)\|w\|\right|
&\le(v-u)\omega(|P|).
\end{aligned}
$$

$w$ 在分段开头取该段的右导数。逐段相减求和，误差至多 $2(t-s)\omega(|P|)$，随网格趋零。这就得到等式。令 $\ell(r)=\int_s^r\|\dot X_u\|\,\mathrm du$，则 $\|X_{s,r}\|\le\ell(r)$，并且每个光滑段上 $\ell'(r)=\|\dot X_r\|$。于是

$$
\|\mathbb X_{s,t}\|\le\int_s^t \ell(r)\|\dot X_r\|\,\mathrm dr
=\tfrac12\ell(t)^2.
$$

最后的等式由每段对 $\ell^2/2$ 积分再相加得到。全程弧长有限只提供一个固定上界 $V_1(X;[0,T])$。若想由这条不等式推出 $2\alpha$-Hölder 界，一项充分条件是存在统一常数 $C$，使每个 $[s,t]$ 都有 $V_1(X;[s,t])\le C(t-s)^\alpha$。对一列路径使用这个推论时，常数还需对整列统一才能得出统一的二阶界。例如正文的小圆序列各自有有限弧长，弧长及速度上界都随 $n$ 增长，二阶统一界来自单独的拼接估计。

</div>

<div data-mb-solution="rough-sol-02-04" data-mb-for="rough-02-04">

**2.4　直线的全部弱几何提升。** 记 $H=e_1\otimes e_2-e_2\otimes e_1$。直线的光滑提升是 $B_{s,t}=\tfrac12(t-s)^2e_1\otimes e_1$。对任意满足条件的 $\mathbb X$，$D=\mathbb X-B$ 可加且反对称。反对称张量空间在二维由 $H$ 张成，所以存在唯一 $k_t$ 满足 $D_{0,t}=k_tH$，其中 $k_0=0$。由可加性

$$
\mathbb X_{s,t}=\tfrac12(t-s)^2 e_1\otimes e_1+(k_t-k_s)H.
$$

二阶界推出 $k$ 是 $2\alpha$-Hölder，因为 $\|(k_t-k_s)H\|=|k_t-k_s|\,\|H\|$，而 $B$ 有 $2\alpha$-Hölder 界。反过来，任意这样的 $k$ 使上式有二阶界，并因增量可加及 $H$ 反对称而保留 Chen 关系与对称性。若 $\alpha>1/2$，把 $k_t-k_s$ 对任意分割分开求和，绝对值至多为 $[k]_{2\alpha;[s,t]}(t-s)|P|^{2\alpha-1}$，其中这里的半范数仍指增量商上确界。网格趋零推出 $k$ 恒为零，只剩光滑提升。

</div>

<div data-mb-solution="rough-sol-02-05" data-mb-for="rough-02-05">

**2.5　面积随振幅怎样变。** 平面正交变换 $R(x_1,x_2)=(x_1,-x_2)$ 满足 $q(-v)=Rq(v)$，且 $(R\otimes R)Q=-Q$。写 $\lambda_n=n^{1/2-\gamma}$。由积分定义，$Z^n=\lambda_n RX^n$、$\mathbb Z^n=\lambda_n^2(R\otimes R)\mathbb X^n$。所以

$$
[Z^n]_\alpha\le2\pi n^{\alpha-\gamma},
\qquad
\mathbb Z^n_{0,1}=-n^{1-2\gamma}Q .
$$

第一式在三个区间都趋零。若 $\alpha<\gamma<1/2$，第二式的范数发散，故不存在以 $\rho_\alpha$ 收敛的增强子列。若 $\gamma=1/2$，命题 2.3 与 $R\otimes R$ 保范数给出增强极限 $(0,-(t-s)Q)$，其中二阶项在每对端点 $(s,t)$ 取给定值。若 $\gamma>1/2$，命题 2.3 已使 $[\mathbb X^n]_{2\alpha}$ 一致有界，再乘 $\lambda_n^2\to0$，两阶都趋零。

</div>
