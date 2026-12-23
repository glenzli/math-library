# 第十六章　实插值的最低费用就是头部奇异值之和

把算子拆成两个相加的部分，一部分按所有奇异值的总量付钱，另一部分只按最大的放大倍数付钱。压低后者的最大值，前者就不得不多承担一些尖峰。究竟应压到哪个高度？对已经排好序的序列，第一章直接在各坐标上截断；对算子，两个组成部分却未必共用任何一组奇异向量，不能假定最佳拆分从原坐标开始。本章先用任意正交探针证明任何拆法都绕不开头部奇异值，再说明在原算子的奇异方向上削顶确实达到这个下界。

## 16.1 两组正交探针测量头部

令 $H$ 为可分复 Hilbert 空间，沿用第十五章的 $S_p(H)$、$\mathcal B(H)$ 和奇异值 $\sigma_j(X)$。内积在第一项线性。对正整数 $m$ 与 $X\in\mathcal B(H)$，定义
$$
\Phi_m(X)=\sup\left|\sum_{i=1}^{d}\langle Xu_i,v_i\rangle\right|,
$$
其中 $0\le d\le m$，$(u_i)_{i=1}^d,(v_i)_{i=1}^d$ 分别为正交单位组，不要求两组相同；空组给零。置 $\Phi_0=0$。对实数 $t=m+\tau>0$，其中 $m=\lfloor t\rfloor$、$0\le\tau<1$，置 $\Phi_t=(1-\tau)\Phi_m+\tau\Phi_{m+1}$。每个 $\Phi_t$ 都满足三角不等式，因为整数情形是对同一探针集合取上确界，而实数情形是非负组合。直接由 Cauchy–Schwarz 得 $\Phi_t(X)\le t\|X\|_\infty$。

**引理 16.1（Ky Fan 头部和）。** 若 $X$ 紧，则
$$
\Phi_t(X)=\sum_{j=1}^{m}\sigma_j(X)+\tau\sigma_{m+1}(X).
\tag{16.1}
$$

**证明。** 整数情形的下界取前 $m$ 个有效左右奇异方向；维数或秩不足时取全部有效项即可。对上界，写 $Xw=\sum_j \sigma_j(X)\langle w,r_j\rangle l_j$。给定两组长度 $d$ 的探针，令
$$
\alpha_j=\Big(\sum_i|\langle u_i,r_j\rangle|^2\Big)^{1/2},
\qquad
\beta_j=\Big(\sum_i|\langle l_j,v_i\rangle|^2\Big)^{1/2}.
$$
展开配对并在每个 $j$ 上用 Cauchy–Schwarz，其绝对值至多 $\sum_j\sigma_j\alpha_j\beta_j$。Bessel 不等式给 $\alpha_j,\beta_j\le1$，又有 $\sum_j\alpha_j^2,\sum_j\beta_j^2\le d$，故权重 $\omega_j=\alpha_j\beta_j$ 满足 $0\le\omega_j\le1$ 与 $\sum_j\omega_j\le m$。这也保证上述估计的级数绝对收敛。因 $\sigma_j$ 递减，把第 $m$ 项之后的权重统按 $\sigma_m$ 估计，得到
$$
\sum_j\sigma_j\omega_j
\le \sum_{j\le m}\sigma_j\omega_j
+\sigma_m\Big(m-\sum_{j\le m}\omega_j\Big)
\le \sum_{j\le m}\sigma_j .
$$
补零约定也包含有限秩情形。实数公式由定义插值而得。

## 16.2 削顶给出精确拆分

**定理 16.2（迹类与算子范数的精确 $K$ 泛函）。** 对任意紧算子 $X$ 及 $t>0$，
$$
K(t,X;S_1(H),\mathcal B(H))=\Phi_t(X).
\tag{16.2}
$$
设 $c=\sigma_{\lfloor t\rfloor+1}(X)$，在相同的左右奇异方向上把 $\sigma_j$ 拆成 $(\sigma_j-c)_+$ 与 $\min(\sigma_j,c)$，即达到下确界。

**证明。** 任何拆分 $X=A+B$ 都满足
$$
\Phi_t(X)\le\Phi_t(A)+\Phi_t(B)\le\|A\|_1+t\|B\|_\infty.
$$
第一部分用引理 16.1，第二部分只用一般有界算子的探针估计，因而没有预设拆出的 $B$ 紧。反之，按题述截断得到 $A,B$。若 $c>0$，严格超过 $c$ 的奇异值至多 $\lfloor t\rfloor$ 个；若 $c=0$，原算子已经至多该秩。故 $A$ 是有限秩，且 $\|B\|_\infty\le c$。总费用不超过
$$
\sum_{j\le m}(\sigma_j-c)+tc
=\sum_{j\le m}\sigma_j+\tau c=\Phi_t(X),
$$
与任意拆法下界相合。特别地，若 $t<1$，可以全部交给算子范数端；若 $t$ 恰为正整数，在相邻两奇异值之间选截断高度也可最优。同值奇异方向不需要额外拆开。

例如奇异值为 $6,3,1$ 时，$K(3/2,X)=6+3/2$。将这三个坐标按索引简单切成两组并不总最优：这里应在高度 $3$ 拆第一奇异值为 $3+3$，把被削下来的 $3$ 交给迹类端。

**引理 16.3（实插值的中间元素确实是紧的）。** 对任何 $1\le p_0<\infty$、$0<\theta<1$、$1\le q\le\infty$，$(S_{p_0},\mathcal B(H))_{\theta,q}$ 的元素为紧算子。

**证明。** 对任何拆分，$\operatorname{dist}_\infty(X,\mathcal K(H))\le\|B\|_\infty$，其中 $\mathcal K(H)$ 是紧算子闭子空间，故此距离不超过 $K(t,X)/t$。若插值范数有限，由 $K(\,\cdot\,,X)$ 单调，积分在 $[t,2t]$ 上给
$$
K(t,X)\le 2^\theta(\log 2)^{-1/q}t^\theta\|X\|_{\theta,q}.
$$
$q=\infty$ 用同一区间的本性上界，令 $(\log2)^0=1$。于是距离随 $t\to\infty$ 为零。

## 16.3 弱范数看到的是整条尾巴

令 $s_X(r)=\sigma_{\lceil r\rceil}(X)$，$r>0$；整数点取值不影响积分。设 $1<p<\infty$，$p'=p/(p-1)$，$\theta=1-1/p$。对紧算子定义重排量
$$
R_{p,q}(X)=\big\|r^{1/p}s_X(r)\big\|_{L^q((0,\infty),dr/r)}.
$$

**定理 16.4（Lorentz–Schatten 量与精确的有限秩距离）。** 当 $1\le q\le\infty$，
$$
R_{p,q}(X)\le
\|X\|_{(S_1,\mathcal B(H))_{\theta,q}}
=\left\|t^{-\theta}\int_0^t s_X(r)\,dr\right\|_{L^q(dt/t)}
\le p'R_{p,q}(X).
\tag{16.3}
$$
有限 $q$ 时，有限秩算子在这个空间中稠密。$q=\infty$ 时，令 $\mathcal F$ 为有限秩算子集合，则
$$
\inf_{F\in\mathcal F}\|X-F\|_{\theta,\infty}
=\limsup_{t\to\infty}t^{-\theta}\int_0^t s_X(r)\,dr.
\tag{16.4}
$$
故有限秩闭包恰由满足 $j^{1/p}\sigma_j(X)\to0$ 的元素组成。

**证明。** 引理 16.3 排除所有不紧的候选；对紧算子，式（16.2）等于阶梯函数的积分。上下界直接对计数测度上的序列用定理 5.5：其递减重排是 $s_X$（除去整数断点），所以相同的平均不等式适用。本章写的是算子插值范数与重排量的等价，不宣称未平均的重排量本身给出同一个范数。取 $q=p$，有 $R_{p,p}(X)^p=\sum_j\sigma_j(X)^p$。

令 $X_N$ 只保留前 $N$ 个奇异方向，则 $X-X_N$ 的奇异值为 $\sigma_{N+j}(X)$，逐点趋零并被原序列支配。对有限 $q$，由支配收敛与式（16.3）得到范数收敛。对 $q=\infty$，任取有限秩 $F$，有 $K(t,F)\le\|F\|_1$。$K(t,X-F)\ge K(t,X)-K(t,F)$，对 $t\to\infty$ 取上极限，得到式（16.4）的下界。为证上界，给定 $T>0$，对 $0<t\le T$ 有
$$
t^{-\theta}K(t,X-X_N)\le T^{1-\theta}\sigma_{N+1}(X);
$$
对 $t\ge T$，因尾序列小于原序列，归一化费用不超过 $\sup_{t\ge T}t^{-\theta}K(t,X)$。先令 $N\to\infty$，再令 $T\to\infty$，得反向界。这里归一化费用连续，本性上确界可用普通上确界。

若右端为零，从 $j\sigma_j(X)\le \int_0^j s_X(r)\,dr$ 推出 $j^{1/p}\sigma_j(X)\to0$。若后者成立，则给定 $\varepsilon>0$，当 $r\ge R$ 充分大有 $s_X(r)\le \varepsilon r^{-1/p}$。积分中 $[0,R]$ 的固定贡献在乘 $t^{-\theta}$ 后趋零，其余贡献至多 $p'\varepsilon$。得反向结论。

这一距离与算子范数下的距离不同。任何紧算子在算子范数下都能舍弃足够多的尾巴；弱实插值范数要求剩余奇异值不仅最终很小，还要比给定的幂律更快消失。

## 习题

[本章习题解答](SOLUTIONS.md#第十六章)

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 奇异值为 $4,4,1$ 的算子，求全部 $K(t,X;S_1,\mathcal B)$。找出 $t=3/2$ 和 $t=2$ 时在奇异方向上削顶的所有最优高度 $0\le c\le4$。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 令 $u_1,u_2$ 正交单位，$v_1,v_2$ 单位，$A(w)=a\langle w,u_1\rangle v_1$、$B(w)=b\langle w,u_2\rangle v_2$，其中 $a\ge b>0$。分别在 $v_1\perp v_2$ 和 $v_1=v_2$ 两种情形下计算 $K(t,A+B)$，并比较 $t\ge2$ 的费用。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 设 $Xe_j=j^{-1/p}e_j$，$1<p<\infty$。求 $\|X\|_{(S_1,\mathcal B)_{1-1/p,\infty}}$ 和它到有限秩的距离；再判断任何有限 $q$ 的成员资格。

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 若 $H$ 无限维且 $U$ 为等距算子（不要求满射），证明 $K(t,U;S_1,\mathcal B)=t$。它的有限维输入空间限制也都是等距，但为何不能用某个固定有限秩近似代替它算出中间范数？

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 令 $X$ 紧，其奇异值非增排列。证明 $\Phi_t(X)$ 也等于
$$
\sup\left|\sum_{i=1}^d \lambda_i\langle Xu_i,v_i\rangle\right|
$$
其中两个正交单位组同长 $d<\infty$，$0\le\lambda_i\le1$、$\sum_{i=1}^d\lambda_i\le t$。由此说明，对于任意两列正交单位向量，沿这些向量抽出的配对数，即使不先排序，也不会增大 $K(t)$。

</div>
