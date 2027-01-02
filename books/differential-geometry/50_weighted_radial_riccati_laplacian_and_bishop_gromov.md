# 第五十章　有限有效维径向 Riccati 不等式与加权 Bishop–Gromov 比较

第四十八章在加权 Bochner 公式中引入有限有效维数及 Bakry–Émery Ricci 曲率。该曲率不仅控制加权 Laplace 算子的谱，也控制测地球的相对体积增长，与第十七章普通 Ricci 下界的比较定理相对应。本章建立由测地球平均曲率和权函数径向导数组成的 Riccati 不等式，并分析真实维数与有效维数不同时的初始渐近及体积归一化。

## 50.1 加权径向 Jacobian

设 $(M^n,g)$ 是完备连通、无边界的黎曼流形，$n\ge2$，$f\in C^\infty(M)$。本章采用不要求归一化的正测度 $d\mu=e^{-f}d\operatorname{vol}_g$ 及加权 Laplace 算子 $L=\Delta-\langle\nabla f,\nabla\cdot\rangle$，并假定某个实数 $N>n$ 满足

$$
 \operatorname{Ric}_f^N=
 \operatorname{Ric}+\nabla^2 f-\frac{df\otimes df}{N-n}
 \ \ge (N-1)\kappa g
 \tag{50.1}
$$

其中 $\kappa\in\mathbb R$；不要求 $N$ 为整数。$f$ 为常数且取 $N=n$ 的无权情形已在第十七章讨论。

固定基点 $o$，距离函数 $r=d(o,\cdot)$。对任一单位方向 $u\in S_oM$，令 $\gamma(t)=\exp_o(tu)$，$c(u)$ 为其切割时刻。对 $0<t<c(u)$，距离光滑，标准极坐标体积密度为 $J(t,u)>0$，有

$$
 \frac{J'}{J}=m(t)=\Delta r(\gamma(t)),\qquad
 m'=-\|\nabla^2 r\|^2-\operatorname{Ric}(\gamma',\gamma').
 \tag{50.2}
$$

后一式由第十六章测地球形算子的 Riccati 方程取迹得到（Hessian 的径向分量为零）。令

$$
 J_f(t,u)=e^{-f(\gamma(t))}J(t,u),\qquad
 m_f(t)=\frac{J_f'}{J_f}=m(t)-\frac d{dt}f(\gamma(t)).
 \tag{50.3}
$$

因此 $m_f=Lr(\gamma(t))$，即加权径向体积密度的对数导数。

## 50.2 有限有效维径向 Riccati 不等式

**定理 50.1。** 在 (50.1) 条件下，沿任一未达切割点的单位最短径向段，

$$
 m_f'\le-\frac{m_f^2}{N-1}-(N-1)\kappa.
 \tag{50.4}
$$

**证明。** 记 $d=N-n>0$，$q=(f\circ\gamma)'(t)$ 表示沿 $\gamma$ 的导数。由 (50.2) 和 $f''=\nabla^2 f(\gamma',\gamma')$，

$$
 \begin{aligned}
 m_f'
 &=-\|\nabla^2r\|^2-\operatorname{Ric}_f^N(\gamma',\gamma')-\frac{q^2}{d}\\
 &\le -\frac{m^2}{n-1}-\frac{q^2}{d}-(N-1)\kappa .
 \end{aligned}
$$

Hessian 的非径向部分有 $n-1$ 个特征值，其平方和不小于迹的平方除以 $n-1$。对向量 $(m/\sqrt{n-1},-q/\sqrt d)$ 与 $(\sqrt{n-1},\sqrt d)$ 应用 Cauchy–Schwarz 不等式，得到

$$
 \frac{m^2}{n-1}+\frac{q^2}{d}
       \ge\frac{(m-q)^2}{(n-1)+d}
       =\frac{m_f^2}{N-1}.
 \tag{50.5}
$$

代入即得 (50.4)。证毕。

有限维加权 Ricci 张量中的修正项提供了吸收 $q^2$ 的贡献；无穷有效维曲率下界本身不足以推出相同的有限维体积比较。

## 50.3 常曲率模型的 Laplace 比较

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

由于基点存在正的正常邻域半径，并且单位方向球紧致，上述渐近的余项可在所有单位方向上一致控制：$J(t,u)=t^{n-1}(1+O(t^2))$，而 $f(\gamma(t))=f(o)+O(t)$。因此可选择与方向无关的充分小的正比较区间。

$$
 m_f-h=\frac{n-N}{t}+O(1)<0
$$

上述不等式对所有充分小的正 $t$ 成立。在 $0<t<\min(c(u),b_\kappa)$，令 $w=m_f-h$。由 (50.4) 减去模型方程，得到 $w'\le-(m_f+h)w/(N-1)$。从任一充分小的 $\epsilon>0$ 积分这一线性微分不等式，得到

$$
 w(t)\le w(\epsilon)
   \exp\left(-\int_\epsilon^t\frac{m_f+h}{N-1}\,ds\right)<0.
$$

从而

$$
 \boxed{Lr<(N-1)\frac{s_\kappa'(r)}{s_\kappa(r)}}
 \tag{50.6}
$$

该式成立于未达到切割时刻或模型端点的径向点。严格性来自真实维数 $n$ 小于 $N$ 及权函数在基点光滑有限，而非独立于各流形的统一常数改进。在普通 Ricci 的 $N=n$ 比较中，基点渐近差的首项为零，需采用第十七章的方法，且允许等号。

## 50.4 切割集与分布 Laplace 比较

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

若 $\kappa>0$，测试函数的支撑半径可取严格小于 $b_\kappa$ 的统一上界，因此 (50.7) 中需要使用点态估计的积分区域远离模型奇异端点。基点与切割集均为零体积集合；(50.8) 是关于分布的非严格不等式，而不是宣称切割集上存在经典 Laplace 值。

$$
 \langle Lr,\varphi\rangle_\mu
 \le \int_M \varphi\,(N-1)\frac{s_\kappa'(r)}{s_\kappa(r)}\,d\mu.
 \tag{50.8}
$$

切割集的边界贡献在加权 Laplace 的分布意义下为非正项。

## 50.5 加权 Bishop–Gromov 体积比较

由 (50.3) 及 (50.6)，

$$
 \frac d{dt}\log\frac{J_f(t,u)}{s_\kappa(t)^{N-1}}
      =m_f-(N-1)s_\kappa'/s_\kappa<0.
$$

在切割时刻及其后将 $J_f$ 延拓为零，记为 $\widetilde J_f$。截断至多产生向下跳跃，因此各方向的 $\widetilde J_f/s_\kappa^{N-1}$ 仍为非增函数。

$$
 \mathcal A(t)=\int_{S_oM}\widetilde J_f(t,u)\,du,\qquad
 V_{N,\kappa}(R)=\int_0^R s_\kappa(t)^{N-1}\,dt.
$$

则 $H(t)=\mathcal A(t)/s_\kappa(t)^{N-1}$ 非增。实际球体积为 $\mu(B(o,R))=\int_0^R H(t)s_\kappa(t)^{N-1}\,dt$。因此体积比是 $H$ 在区间 $(0,R)$ 上以正密度 $s_\kappa^{N-1}$ 加权的平均。延长区间只加入不大于此前平均的函数值，得到

更确切地，$H$ 可以在零处无界，但 $H(t)s_\kappa(t)^{N-1}=\mathcal A(t)$ 在任一有限半径上的积分有限。对充分小的正半径，所有方向均未截断，(50.6) 使 $H$ 严格递减；故对任意 $0<r<R<b_\kappa$，前段平均严格大于后段平均，(50.9) 实际为严格不等式。这里仅保留非严格形式作为统一比较表达。

$$
 \boxed{\frac{\mu(B(o,R))}{V_{N,\kappa}(R)}
 \le\frac{\mu(B(o,r))}{V_{N,\kappa}(r)},\qquad 0<r<R<b_\kappa.}
 \tag{50.9}
$$

模型积分未包含单位球面的面积因子，因为 $N$ 为有效维数，$N$ 可以是非整数，且任意固定的正常数因子在相对体积比较中相消。特别地，$\kappa=0$ 时有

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

**练习 50.2。** 欧氏 $\mathbb R^n$ 上取常权 $f=0,\kappa=0,N>n$，计算 $m_f$、模型量 $h$ 和 50.5 节的体积比，验证径向比较及小半径时的发散行为。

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
