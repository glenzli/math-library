# 第九章　从两张开集拼出球面的 de Rham 上同调

把球面的北极去掉，剩下的部分可以摊成平面；把南极去掉也一样。每块都没有正次数的 de Rham 上同调，整只球却仍有积分不为零的二形式，不能是外微分。多出来的这一类并不藏在两块内部，而藏在两块的交叠怎样拼接。要看到它，得把交叠上的闭形式转换成整只球上的高一阶闭形式。

## 9.1 两块开集间的差怎样任意指定

设 $M=U\cup V$，两块均开，记 $W=U\cap V$。在各次数的形式空间上取
$$
0\longrightarrow \Omega^k(M)
\xrightarrow{\,r\,}\Omega^k(U)\oplus\Omega^k(V)
\xrightarrow{\,j\,}\Omega^k(W)\longrightarrow0,
$$
其中 $r(\omega)=(\omega|_U,\omega|_V)$、$j(a,b)=a|_W-b|_W$。两个限制相同的局部形式能逐点粘合为唯一全局形式，因此 $r$ 单射且其像恰是 $j$ 的核。为证 $j$ 满射，用第七章的光滑配分单位，选 $\chi_U+\chi_V=1$，使各自支撑包含在相应开集中。对于 $\eta\in\Omega^k(W)$，令 $a=\chi_V\eta$ 在 $U$ 上作零延拓，$b=-\chi_U\eta$ 在 $V$ 上作零延拓。延拓是光滑的：例如 $U\setminus V$ 上的每点有一个邻域不碰到 $\chi_V$ 的支撑，故临近那里就已恒零。于是 $j(a,b)=\eta$。使用配分单位是为了光滑地延拓，不是为了把 $\eta$ 变成局部恰当形式。

## 9.2 连接映射把拼接差抬高一阶

若 $\eta$ 在 $W$ 上闭，选 $j(a,b)=\eta$。因 $d\eta=0$，$da$、$db$ 在交叠上相同，故粘成 $M$ 上一个闭的 $(k+1)$ 形式 $\omega$。定义 $\partial[\eta]=[\omega]$。若改用另一对提升，两对之差可粘为全局形式 $\gamma$；所以所得 $\omega$ 的差为 $d\gamma$。若 $\eta$ 改成 $\eta+d\xi$，提升 $\xi$ 为一对 $(a_\xi,b_\xi)$，把 $(a,b)$ 改成 $(a+da_\xi,b+db_\xi)$ 不改变 $da,db$。因此 $\partial$ 不依赖这两种选择。

**定理 9.1（de Rham 的 Mayer–Vietoris 正合列）。** 对上述覆盖，每一相邻段
$$
\cdots\longrightarrow H^k_{\mathrm{dR}}(M)\xrightarrow{r}
H^k_{\mathrm{dR}}(U)\oplus H^k_{\mathrm{dR}}(V)
\xrightarrow{j} H^k_{\mathrm{dR}}(W)
\xrightarrow{\partial} H^{k+1}_{\mathrm{dR}}(M)\longrightarrow\cdots
$$
都正合，因而每个箭头的像等于下一个箭头的核。

**证明。** 若一对闭形式 $(a,b)$ 经 $j$ 所得类为零，写 $a|_W-b|_W=d\xi$。提升 $\xi$ 后，分别从 $a,b$ 中减去提升的外微分；所得闭形式在交叠一致，能粘成全局闭形式，且各自的类没变。所以 $\ker j=\operatorname{im}r$，反向包含直接由全局限制一致得到。

若 $[\eta]\in\ker\partial$，选一个提升 $(a,b)$，并设由 $da,db$ 粘成的形式等于 $d\gamma$。从 $a,b$ 分别减去 $\gamma$ 的限制，得到一对闭形式，交叠差仍等于 $\eta$。反过来如果已能用一对闭形式提升 $\eta$，它们的微分为零。因此 $\ker\partial=\operatorname{im}j$。

最后，若全局的闭 $(k+1)$ 形式 $\omega$ 在 $U$ 与 $V$ 上分别等于 $da$、$db$，那么 $\eta=a|_W-b|_W$ 闭，且 $\partial[\eta]=[\omega]$。反过来，由连接映射得到的类按构造在两块上各自恰当，所以 $\ker r=\operatorname{im}\partial$。序列开头负次数为零；零次的全局函数若两个限制都是零，本来就为零。证毕。

这就是逐步粘合形式的计算规则。方法与 [Bott、Tu 的 de Rham 理论及 Mayer–Vietoris 一节](https://people.math.harvard.edu/~ctm/home/text/others/bott/bott_tu/bott_tu.pdf#page=6) 一致；下面把连接映射的一个代表及其方向也算出。

## 9.3 球面的二形式为什么多了一类

给球面 $S^2$ 取外法向定向。令 $U$ 为去南极的开集、$V$ 为去北极的开集。两块分别可立体投影到 $\mathbb R^2$，正次数上同调为零；交叠 $W$ 由高度 $z\in(-1,1)$ 与经度方向 $S^1$ 唯一参数化，光滑同伦等价于圆周。特别地三块均连通。零次的交叠差 $\mathbb R\oplus\mathbb R\to\mathbb R$ 满射，所以连接到 $H^1(S^2)$ 的箭头为零；而下一组 $H^1(U)\oplus H^1(V)=0$，由正合性得 $H^1(S^2)=0$。相邻片段给
$$
0\longrightarrow H^1_{\mathrm{dR}}(W)
\xrightarrow{\partial}H^2_{\mathrm{dR}}(S^2)\longrightarrow0,
$$
故 $H^2_{\mathrm{dR}}(S^2)\simeq\mathbb R$。高于二次的形式不存在。

还能把这个同构精确归一化。让 $\eta$ 为第八章圆周上的归一角形式从经度投影拉回。沿高度取平滑截止 $\chi(z)$，在南极附近为 $1$、北极附近为 $0$。选择 $a=\chi\eta$ 于 $U$、$b=(\chi-1)\eta$ 于 $V$，在各自未定义的极点附近以零延拓。它们在交叠上的差是 $\eta$。因此 $\partial[\eta]$ 的全局代表 $\omega$ 在交叠为 $d\chi\wedge\eta$，极点附近为零。在坐标
$$
X(\theta,z)=(\sqrt{1-z^2}\cos\theta,\sqrt{1-z^2}\sin\theta,z)
$$
中，$X_\theta\times X_z=X$ 指向外，所以 $d\theta\wedge dz$ 是正定向，而 $\eta=d\theta/(2\pi)$。于是
$$
\int_{S^2}\omega=-\int_{-1}^1\chi'(z)\,dz=1.
$$
恰当二形式的积分由无边界球面上的 Stokes 定理为零。结合 $H^2$ 是一维且已有积分为 $1$ 的类，证明了球面上二形式恰当当且仅当积分为零。这比仅构造一个非恰当例子强：它还说明了不存在第二个独立的二阶障碍。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 将 $S^1$ 覆盖为分别去掉两个不同点的开弧 $U,V$。计算零次的交叠差映射的像，再仅用正合列重算 $H^1_{\mathrm{dR}}(S^1)$ 的维数。说明这个计算和球面覆盖的零次差映射有什么不同。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 设 $\sigma=x\,dy\wedge dz+y\,dz\wedge dx+z\,dx\wedge dy$ 限制到单位球。对实数 $c$ 求 $(c+z)\sigma$ 的积分，判断它何时恰当。恰当时写出一个显式原一形式。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 如果交换开集 $U,V$ 的顺序，但仍把交叠差定义成“先写的那一块减后写的那一块”，证明对于同一个交叠类 $[\eta]$，连接映射的输出变号。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 对球面取两个不同的南北截止函数 $\chi_1,\chi_2$，均在南极附近为 $1$、北极附近为 $0$。不用维数和积分的论证，直接证明 $d\chi_1\wedge\eta$ 与 $d\chi_2\wedge\eta$ 给同一个全局上同调类。

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 用标准的两张立体投影坐标图和交叠 $S^{n-1}\times(-1,1)$，从 $S^1$ 开始归纳计算 $H^k_{\mathrm{dR}}(S^n)$（$n\ge2$）。需单独说明为什么一次上同调为零，而不能直接把含 $H^0$ 的序列当作两个正次数之间的同构。

</div>
