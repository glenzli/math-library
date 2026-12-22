# 第七章　真空 Maxwell 方程怎样限制传播速度

看一束光通过一个平面时，可以从两侧测量电场和磁场。可是在一个没有电荷也没有电流的空区里，能量到底从哪边流过来？只知道电场和磁场各自满足波动方程，还不能读出二者怎样配对。Maxwell 方程直接规定了这种配对：它既给出一个能穿过面的能量流，也给出每一处能量流的上限。把这个上限用在逐渐收缩的球上，就能证明光信号的有限传播，而不只是在单色平面波上读一个速度。

## 7.1 哪些波动解才是电磁场

设 $\varepsilon_0,\mu_0>0$，$c=1/\sqrt{\varepsilon_0\mu_0}$。在真空、无电荷和无电流的开时空区域取实值 $C^2$ 场 $\mathbf E,\mathbf B$，采用 Maxwell 方程
$$
\partial_t\mathbf B=-\nabla\times\mathbf E,\qquad
\partial_t\mathbf E=c^2\nabla\times\mathbf B,\qquad
\nabla\cdot\mathbf E=\nabla\cdot\mathbf B=0. \tag{7.1}
$$
取前两个方程的散度，可知在一个空间点可沿时间跟踪的区间内，$\nabla\cdot\mathbf E$ 和 $\nabla\cdot\mathbf B$ 各自不变。因此在通常的固定空间初值问题中，只需在初始时刻满足两个零散度条件，此后的旋度演化会保持它们；若初始错误，演化也不会把它修掉。

对 $\partial_t\mathbf E$ 再求导，把另一条旋度方程代入，得 $\partial_t^2\mathbf E=-c^2\nabla\times(\nabla\times\mathbf E)=c^2\Delta\mathbf E$，最后一步使用 $\nabla\cdot\mathbf E=0$。磁场同理。因此两场各满足以 $c$ 为速度的波动方程，但独立选取两条波动方程的初速度，一般不满足 (7.1) 的配对条件。这个区别在练习 7.5 可以直接检验。

**例题 7.1（沿坐标轴行进的一对场）。** 取 $k>0$、实常数 $E_*$，记 $\vartheta=kx_1-ckt$，设
$$
\mathbf E=E_*\mathbf e_2\cos\vartheta,\qquad
\mathbf B=(E_*/c)\mathbf e_3\cos\vartheta .
$$
它们的散度都为零。$\partial_t\mathbf B=kE_*\mathbf e_3\sin\vartheta$，正好是 $-\nabla\times\mathbf E$；$\partial_t\mathbf E=ck E_*\mathbf e_2\sin\vartheta$，正好是 $c^2\nabla\times\mathbf B$。若将磁场的符号反过来却保留相位，则不再是这一对解。沿相位不变的点满足 $x_1=ct+\text{常数}$；下面要验证能量也确实朝这一方向传输。

## 7.2 场的能量和穿过面的通量

定义能量密度 $u$ 与 Poynting 向量 $\mathbf S$ 为
$$
u=\frac{\varepsilon_0}{2}|\mathbf E|^2+\frac{1}{2\mu_0}|\mathbf B|^2,\qquad
\mathbf S=\frac1{\mu_0}\mathbf E\times\mathbf B.
$$

**命题 7.2（局部守恒和通量上界）。** 对 (7.1) 的解，
$$
\partial_t u+\nabla\cdot\mathbf S=0,\qquad |\mathbf S|\le cu. \tag{7.2}
$$

**证明。** 将 $\partial_t u=\varepsilon_0\mathbf E\cdot\partial_t\mathbf E+\mu_0^{-1}\mathbf B\cdot\partial_t\mathbf B$ 的导数用 (7.1) 替换，使用 $\varepsilon_0c^2=1/\mu_0$，得到
$$
\partial_tu=\mu_0^{-1}\left[\mathbf E\cdot(\nabla\times\mathbf B)-\mathbf B\cdot(\nabla\times\mathbf E)\right].
$$
这恰是 $-\mu_0^{-1}\nabla\cdot(\mathbf E\times\mathbf B)$。对大小作估计，先用 $|\mathbf E\times\mathbf B|\le|\mathbf E||\mathbf B|$，再取 $X=\sqrt{\varepsilon_0}|\mathbf E|$、$Y=|\mathbf B|/\sqrt{\mu_0}$，得到 $|\mathbf S|\le cXY\le c(X^2+Y^2)/2=cu$。非零能量处取等号，当且仅当 $\mathbf E\perp\mathbf B$ 且 $|\mathbf B|=|\mathbf E|/c$。证毕。

对有光滑边界的固定体积，(7.2) 的积分式说明内部能量减少量由指向外侧的通量给出；对周期盒，配对面的通量恰好抵消，因此总场能不变。在例题 7.1 中两种场能各占一半，$u=\varepsilon_0 E_*^2\cos^2\vartheta$，且 $\mathbf S=cu\mathbf e_1$。朝 $+x_1$ 的能量流与相位移动同向；这个等号是该对场的特点，不表示任意电磁场每一点都在以 $c$ 向同一个方向输运。可对照 [David Tong 的 Electromagnetism 讲义中 Poynting 向量和电磁波的小节](https://www.damtp.cam.ac.uk/user/tong/em/em.pdf#page=100)。

## 7.3 一个收缩球的能量不能凭空增加

**定理 7.3（真空初值的局部依赖域）。** 给定中心 $x_*$ 和 $R>0$。若两组光滑真空解在初始球 $|x-x_*|<R$ 上相同，并在包含闭锥
$$
0\le t\le R/c,\qquad |x-x_*|\le R-ct
$$
的区域内满足方程，则它们在该锥内圆球的内部相同，并在锥尖 $(R/c,x_*)$ 也相同。

**证明。** 由于方程线性，作差后只需证明初始为零的场在锥内为零。让 $K_t$ 为以 $x_*$ 为中心、半径 $R-ct$ 的球，令 $\mathcal U(t)=\int_{K_t}u(t,x)\,d^3x$。对 $0<t<R/c$，先按半径对球积分，再用积分的上限微分公式，得
$$
\mathcal U'(t)=\int_{K_t}\partial_tu\,d^3x-c\int_{\partial K_t}u\,dA
=-\int_{\partial K_t}(\mathbf S\cdot\mathbf n+cu)\,dA.
$$
第二个等号用了 (7.2) 和散度定理，$\mathbf n$ 是外法向。因为 $\mathbf S\cdot\mathbf n\ge-|\mathbf S|\ge-cu$，积分右端非正。初始 $\mathcal U(0)=0$；能量非负，故 $\mathcal U(t)=0$。连续的非负能量密度只要在球内一点为正，就会在一点邻域的积分为正。因此球内两场皆零，到锥尖取连续极限即可。证毕。

这个证明使用的是局部的能量控制，不假设全空间能量有限。对理想真空初值，如果只在远处改动，而该改动还没有时间以速度 $c$ 走到观测点，观测点的场就不会变。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**练习 7.1。** 在周期盒上，仅假设两条旋度演化方程。证明两个散度和两个场的空间均值都随时间保持。给出一组始终满足旋度方程但不满足全部真空 Maxwell 方程的非零周期场。

</div>

<div data-mb-exercise="ch07-ex02">

**练习 7.2。** 设 $\mathbf n$ 是单位向量、$\mathbf e$ 是与其垂直的常向量、$g$ 是任意实 $C^2$ 函数。令 $\xi=\mathbf n\cdot x-ct$。证明 $\mathbf E=\mathbf e\,g(\xi)$、$\mathbf B=(\mathbf n\times\mathbf e)g(\xi)/c$ 满足真空 Maxwell 方程，并求能量流。

</div>

<div data-mb-exercise="ch07-ex03">

**练习 7.3。** 将例题 7.1 的波与等幅逆向波叠加，保持两束的电场都朝 $\mathbf e_2$，但让逆向波的磁场符号正确。写出驻波的两场、瞬时能量流和对一个完整空间周期平均后的能量密度。空间平均的能量流是否为零？

</div>

<div data-mb-exercise="ch07-ex04">

**练习 7.4。** 假定在 $\mathbb R^3$ 上有光滑真空解，且初始两场在 $|x|>R_0$ 都为零，$R_0>0$。用定理 7.3 证明时刻 $t\ge0$ 的两场在 $|x|>R_0+ct$ 都为零，不用全空间能量积分。

</div>

<div data-mb-exercise="ch07-ex05">

**练习 7.5。** 在周期盒中独立求解两条波动方程，初始两场都为零，初速度取 $\partial_t\mathbf E(0,x)=\mathbf e_2\cos(kx_1)$、$\partial_t\mathbf B(0,x)=0$，$k=2\pi/L$。写出显式解。它们的散度是否为零？为什么即使如此，仍不是同一对真空 Maxwell 场？

</div>
