# 第五十章　带权空间中的距离球为什么像另一个维数的模型增长

第四十八章在加权 Bochner 公式中引入有限有效维数及 Bakry–Émery Ricci 曲率。它不仅控制加权 Laplace 算子的谱，而且可以像第十七章的普通 Ricci 下界一样控制测地球的相对体积增长。这里的关键是将测地球曲面平均曲率和权函数的径向变化放进同一个 Riccati 不等式；有效维数与真实维数不相等时，原点的比较初值及体积归一化都必须重新处理。

## 50.1 加权径向 Jacobian

设 $(M^n,g)$ 是完备连通、无边界的黎曼流形，$n\ge2$，$f\in C^\infty(M)$。本章用非必归一化的正测度 $d\mu=e^{-f}d\operatorname{vol}_g$，加权 Laplace 算子 $L=\Delta-\langle\nabla f,\nabla\cdot\rangle$，并假定某个实数 $N>n$ 满足

$$
 \operatorname{Ric}_f^N=
 \operatorname{Ric}+\nabla^2 f-\frac{df\otimes df}{N-n}
 \ \ge (N-1)\kappa g
 \tag{50.1}
$$

其中 $\kappa\in\mathbb R$。因此不需要 $N$ 为整数。$f$ 常值且取 $N=n$ 的情况已由第十七章处理。

固定基点 $o$，距离函数 $r=d(o,\cdot)$。对任一单位方向 $u\in S_oM$，令 $\gamma(t)=\exp_o(tu)$，$c(u)$ 为其切割时刻。对 $0<t<c(u)$，距离光滑，标准极坐标体积密度为 $J(t,u)>0$，有

$$
 \frac{J'}{J}=m(t)=\Delta r(\gamma(t)),\qquad
 m'=-\|\nabla^2 r\|^2-\operatorname{Ric}(\gamma',\gamma').
 \tag{50.2}
$$

后一式由第十六章测地球形算子 Riccati 关系取迹（径向 Hessian 为零）得到。令

$$
 J_f(t,u)=e^{-f(\gamma(t))}J(t,u),\qquad
 m_f(t)=\frac{J_f'}{J_f}=m(t)-\frac d{dt}f(\gamma(t)).
 \tag{50.3}
$$

所以 $m_f=Lr(\gamma(t))$，即加权平均径向膨胀率。

## 50.2 有效维径向不等式

**定理 50.1。** 在 (50.1) 条件下，沿任一未达切割点的单位最短径向段，

$$
 m_f'\le-\frac{m_f^2}{N-1}-(N-1)\kappa.
 \tag{50.4}
$$

**证明。** 记 $d=N-n>0$，$q=f'(\gamma(t))$ 表示沿 $\gamma$ 的导数。由 (50.2) 和 $f''=\nabla^2 f(\gamma',\gamma')$，

$$
 \begin{aligned}
 m_f'
 &=-\|\nabla^2r\|^2-\operatorname{Ric}_f^N(\gamma',\gamma')-\frac{q^2}{d}\\
 &\le -\frac{m^2}{n-1}-\frac{q^2}{d}-(N-1)\kappa .
 \end{aligned}
$$

这里 Hessian 的非径向部分有 $n-1$ 个特征值，平方和不小于迹平方除以 $n-1$。向量 $(m/\sqrt{n-1},-q/\sqrt d)$ 与 $(\sqrt{n-1},\sqrt d)$ 作 Cauchy 不等式，得

$$
 \frac{m^2}{n-1}+\frac{q^2}{d}
       \ge\frac{(m-q)^2}{(n-1)+d}
       =\frac{m_f^2}{N-1}.
 \tag{50.5}
$$

代入即得 (50.4)。证毕。

这个计算表明将加权径向张量的有限维修正项丢掉，会失去吸收 $q^2$ 的那一部分，因而不能从无穷有效维曲率下界直接推出同样的有限维体积比较。

## 50.3 与常曲率模型比较

令

$$
 s_\kappa(t)=\begin{cases}
 \sin(\sqrt\kappa\,t)/\sqrt\kappa,&\kappa>0,\\
 t,&\kappa=0,\\
 \sinh(\sqrt{-\kappa}\,t)/\sqrt{-\kappa},&\kappa<0.
 \end{cases}
$$

定义 $b_\kappa=\pi/\sqrt\kappa$ 若 $\kappa>0$，否则 $b_\kappa=\infty$。在 $0<t<b_\kappa$，有 $s_\kappa>0$、$s_\kappa''=-\kappa s_\kappa$。模型量 $h=(N-1)s_\kappa'/s_\kappa$ 满足 $h'=-(N-1)\kappa-h^2/(N-1)$。

靠近原点，普通球面径向密度的展开给 $m=(n-1)/t+O(t)$；权函数光滑，$q=O(1)$，因此

$$
 m_f-h=\frac{n-N}{t}+O(1)<0
$$

对所有充分小的正 $t$ 成立。在 $0<t<\min(c(u),b_\kappa)$，令 $w=m_f-h$。由 (50.4) 减去模型方程有 $w'\le-(m_f+h)w/(N-1)$。从任一足够小的 $\epsilon>0$ 积分这个线性不等式，给出

$$
 w(t)\le w(\epsilon)
   \exp\left(-\int_\epsilon^t\frac{m_f+h}{N-1}\,ds\right)<0.
$$

从而

$$
 \boxed{Lr<(N-1)\frac{s_\kappa'(r)}{s_\kappa(r)}}
 \tag{50.6}
$$

在上述未达切割或模型端点的点成立。这里严格性来自真实维数 $n$ 小于 $N$ 和权函数在基点处有限光滑，并非更尖锐的统一数值界限。用普通 Ricci 的 $N=n$ 比较时，基点渐近差首项为零，需采用第十七章的方法，允许等号。

## 50.4 切割处的分布不等式

将 (50.6) 的严格点态比较推广到切割集，需要注意距离函数的弱导数。令 $\varphi\ge0$ 为支撑在 $\{0<r<b_\kappa\}$ 的紧支撑光滑测试函数。割迹体积测度为零，且在径向最短区域 $\langle\nabla r,\nabla\varphi\rangle=\partial_t(\varphi\circ\gamma)$。由极坐标积分，

$$
 \begin{aligned}
 \langle Lr,\varphi\rangle_\mu
 &=-\int_M\langle\nabla r,\nabla\varphi\rangle\,d\mu\\
 &=-\int_{S_oM}\int_0^{c(u)}\partial_t(\varphi\circ\gamma)J_f(t,u)\,dt\,du\\
 &\le \int_{S_oM}\int_0^{c(u)}(\varphi\circ\gamma)J_f'(t,u)\,dt\,du.
 \end{aligned}
 \tag{50.7}
$$

不等式来自时间积分分部：起点项消失（测试函数避开基点），若切割时刻有限，则终点项 $-\varphi(\gamma(c(u)))J_f(c(u),u)\le0$；若无穷则紧支撑性使其消失。这里 $J_f$ 在切割方向端点前连续，端点值取左极限，可能为零。各积分可在测试函数所及的有限半径内处理，极坐标 Jacobi 行列式及其导数有相应局部界。因此由 (50.6) 得弱比较

$$
 \langle Lr,\varphi\rangle_\mu
 \le \int_M \varphi\,(N-1)\frac{s_\kappa'(r)}{s_\kappa(r)}\,d\mu.
 \tag{50.8}
$$

切割的边界贡献只能降低加权 Laplace 的分布值，不应被当成一个正的曲率集中项加到不等式另一侧。

## 50.5 加权 Bishop–Gromov 体积比

由 (50.3) 及 (50.6)，

$$
 \frac d{dt}\log\frac{J_f(t,u)}{s_\kappa(t)^{N-1}}
      =m_f-(N-1)s_\kappa'/s_\kappa<0.
$$

将 $J_f$ 在切割时刻后取为零，记为 $\widetilde J_f$。这样只增添向下跳变；对每个方向，$\widetilde J_f/s_\kappa^{N-1}$ 仍非增。设

$$
 \mathcal A(t)=\int_{S_oM}\widetilde J_f(t,u)\,du,\qquad
 V_{N,\kappa}(R)=\int_0^R s_\kappa(t)^{N-1}\,dt.
$$

则 $H(t)=\mathcal A(t)/s_\kappa(t)^{N-1}$ 非增。实际球体积为 $\mu(B(o,R))=\int_0^R H(t)s_\kappa(t)^{N-1}\,dt$。因此体积比是 $H$ 在区间 $(0,R)$ 上以正密度 $s_\kappa^{N-1}$ 加权的平均。延长区间只加入不大于此前平均的函数值，得到

$$
 \boxed{\frac{\mu(B(o,R))}{V_{N,\kappa}(R)}
 \le\frac{\mu(B(o,r))}{V_{N,\kappa}(r)},\qquad 0<r<R<b_\kappa.}
 \tag{50.9}
$$

这里没有所谓标准 $N$ 维球面面积因子，因为 $N$ 可以为非整数，而且该常因子在相对体积比中会相消。特别地 $\kappa=0$ 时有

$$
 \mu(B(o,R))\le(R/r)^N\mu(B(o,r)).
 \tag{50.10}
$$

注意小球 $\mu(B(o,r))=(e^{-f(o)}\omega_n+o(1))r^n$，同时 $V_{N,\kappa}(r)\sim r^N/N$。故 $N>n$ 时二者之比趋于无穷，而不是趋于一。式 (50.9) 提供的是从一个正半径开始比较的相对体积界；不能像无权 $n$ 维模型那样不经额外归一化直接得到绝对模型体积上界。

## 习题

<div data-mb-exercise="ch50-ex01">

**练习 50.1。** 对 $n=3,N=5$，计算 (50.5) 左端减右端的平方表达式，给出其等号条件。

</div>

<div data-mb-exercise="ch50-ex02">

**练习 50.2。** 欧氏 $\mathbb R^n$ 取常权 $f=0,\kappa=0,N>n$，直接计算 $m_f$、模型量 $h$ 和 50.5 节体积比，核对径向比较及小半径发散现象。

</div>

<div data-mb-exercise="ch50-ex03">

**练习 50.3。** 若 $N=4,\kappa=0$，已知某球 $\mu(B(o,2))\le3$，用体积比较写出对 $\mu(B(o,5))$ 的上界。

</div>

<div data-mb-exercise="ch50-ex04">

**练习 50.4。** 对平坦圆柱 $\mathbb R/L\mathbb Z\times\mathbb R$ 的从基点出发的单位方向 $u=(a,b)$（$a^2+b^2=1$），求切割时刻；说明在常权下为何径向密度截断后只增加负的分布跳变。

</div>

<div data-mb-exercise="ch50-ex05">

**练习 50.5。** 推导 (50.9) 的加权平均证明，并说明如果 $H(t)$ 在基点附近严格递减，为什么增大任何有限的正半径都会使体积比严格下降。

</div>

[查看本章题解](SOLUTIONS.md#第五十章)
