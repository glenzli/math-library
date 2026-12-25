# 第一百五十一章　Heisenberg 模型的半阶次椭圆估计

在 Heisenberg CR 模型中，Kohn Laplace 算子的最高阶部分只涉及水平向量场，而不直接包含横向坐标的二阶导数。然而这些水平向量场的括号产生缺失方向；上一章的 Fourier 公式进一步显示，在中间形式次数上能量控制横向频率的绝对值。本章证明这能给出通常 Sobolev 范数的半阶增益，并构造高频序列说明这种估计在模型中的阶数及次数限制。

## 151.1　中间次数的频率能量

沿用第 150 章的模型与规范，设 $m\ge2$，$1\le q\le m-1$，$u$ 为紧支撑光滑切向 $(0,q)$ 形式。令 $Q_b(u)=\|\bar\partial_bu\|^2+\|\bar\partial_b^*u\|^2$，取横向 Fourier 变换 $\widehat u(z,\lambda)=\int e^{-i\lambda t}u(z,t)\,dt$。下文在 $z$ 上的 $L^2$ 范数记为 $\|\cdot\|_z$，包含形式系数的平方和。由 Plancherel 和 (150.7)，
$$
   Q_b(u)=\frac1{2\pi}\int_{\mathbb R}\mathcal E_{q,\lambda}(\widehat u)\,d\lambda,
                 \qquad
   \mathcal E_{q,\lambda}(v)=\sum_j\|A_jv\|_z^2+2\lambda q\|v\|_z^2 .
\tag{151.1}
$$
当 $\lambda\ge0$，右端至少为 $2\lambda q\|v\|_z^2$；若 $\lambda<0$，使用交换关系得 $\mathcal E_{q,\lambda}=\sum_j\|A_j^*v\|_z^2+2|\lambda|(m-q)\|v\|_z^2$。于是设 $c=\min(q,m-q)>0$，全频率都有
$$
                 \mathcal E_{q,\lambda}(v)\ge2c|\lambda|\|v\|_z^2 .
\tag{151.2}
$$
定义 $|D_t|^{1/2}$ 为横向 Fourier 乘子 $|\lambda|^{1/2}$，则
$$
                          2c\||D_t|^{1/2}u\|^2\le Q_b(u).
\tag{151.3}
$$
这就是半个横向导数的控制，不需要 $u$ 支持于小坐标块（其余局部比较则会使用支撑范围）。特别地，在中间次数不能有非零 $L^2$ 的零能量形式：若能量为零，则其 Fourier 变换只能支持在零频率 $\lambda=0$，这个集合 Lebesgue 测度为零，$L^2$ 意义下必为零。

## 151.2　水平导数控制

记 $\mathcal H(u)=\sum_j(\|X_ju\|^2+\|Y_ju\|^2)$，其中 $X_j,Y_j$ 为第 149 章的实水平场。由于 $L_j=(X_j-iY_j)/2$、$\bar L_j=(X_j+iY_j)/2$，两个范数平方相加时交叉项抵消：
$$
                    \mathcal H(u)=2\sum_j
                                    (\|L_ju\|^2+\|\bar L_ju\|^2).
$$
Fourier 变换后，$L_j$ 对应 $-A_j^*$。利用 $[A_j,A_j^*]=2\lambda$ 有 $\|A_j^*v\|_z^2-\|A_jv\|_z^2=2\lambda\|v\|_z^2$。因此结合 (151.1)，
$$
 \mathcal H(u)=4 Q_b(u)+\frac1{2\pi}\int_{\mathbb R}
                                   4(m-2q)\lambda\|\widehat u\|_z^2\,d\lambda .
\tag{151.4}
$$
由 (151.2) 控制第二项的绝对值，
$$
                  \mathcal H(u)\le
                           \left(4+\frac{2|m-2q|}{c}\right)Q_b(u).
\tag{151.5}
$$
若 $m=2q$，(151.4) 中第二项消失，这也可以从 (150.6) 看出，此时 Kohn Laplace 恰为水平平方和的负四分之一。

这些恒等式说明“缺少横向二阶导数”并非“横向无控制”：一方面水平导数有完整一阶控制，另一方面 (151.3) 给横向半阶控制。下一节将它们合成普通各向同性 Sobolev 范数的局部估计。

## 151.3　普通 $H^{1/2}$ 的局部估计

设 $u$ 的 $z$ 支撑包含于 $|z|\le R_0$，$R_0$ 固定，允许 $t$ 支撑任意紧。在横向 Fourier 变换后，对每个 $\lambda$，
$$
       \widehat X_j=\partial_{x_j}+2i\lambda y_j,\qquad
       \widehat Y_j=\partial_{y_j}-2i\lambda x_j .
$$
记 $v=\widehat u(\cdot,\lambda)$，$E_{\mathrm{hor}}(v)=\sum_j(\|\widehat X_jv\|_z^2+\|\widehat Y_jv\|_z^2)$。由于 Fourier 变换只沿 $t$ 作，$v$ 的 $z$ 支撑仍受 $R_0$ 限制。由三角不等式（把导数组成一个向量范数）
$$
                           \|\nabla_z v\|_z\le E_{\mathrm{hor}}(v)^{1/2}
                                                       +2R_0|\lambda|\|v\|_z,
\tag{151.6}
$$
这里 $\nabla_z$ 指全部 $2m$ 个实坐标导数。

再沿 $z$ 作 Fourier 变换，记实共变量为 $\xi\in\mathbb R^{2m}$，采用一致的 Plancherel 归一化。普通 $H^{1/2}$ 范数的平方由乘子 $(1+|\xi|^2+\lambda^2)^{1/2}$ 权重定义。由 $(1+|\xi|^2+\lambda^2)^{1/2}\le1+|\xi|+|\lambda|$，以及 Cauchy–Schwarz，
$$
              \int_{\mathbb R^{2m}}|\xi|\,|\widehat v(\xi)|^2
                         \frac{d\xi}{(2\pi)^{2m}}
                                  \le\|\nabla_z v\|_z\|v\|_z.
$$
代入 (151.6)，并在全部 $\lambda$ 上积分，最后用 $ab\le(a^2+b^2)/2$，得到常数 $C_{R_0}>0$ 使
$$
                \|u\|_{H^{1/2}}^2
                    \le C_{R_0}\big(\|u\|^2+\mathcal H(u)
                                             +\||D_t|^{1/2}u\|^2\big).
$$
结合 (151.3) 和 (151.5)，
$$
                          \|u\|_{H^{1/2}}^2
                                  \le C\big(Q_b(u)+\|u\|^2\big)
                    \quad(1\le q\le m-1,\ |z|\le R_0).
\tag{151.7}
$$
其中 $C$ 只依赖固定的 $m,q,R_0$ 及范数规范。这是 Heisenberg 模型上的半阶次椭圆估计。证明仅使用模型的显式水平场及 Fourier 计算；推广到一般严格拟凸边界，需要进一步的局部几何和估计工作，不能简单假设任意边界等同于模型。

## 151.4　高频序列与估计的端点和阶数

选择紧支撑平滑截断 $\chi(z)$，在零点附近为 $1$，以及非零紧支撑平滑函数 $\psi(t)$。令 $N$ 为正整数，取
$$
              u_N=N^{m/2}\chi(z)e^{-N|z|^2}\psi(t)e^{iNt}\,d\bar z_I,
                                      \qquad |I|=q .
\tag{151.8}
$$
变量代换 $v=\sqrt{N}z$ 表明其 $L^2$ 范数平方趋于严格正的常数 $\|\psi\|^2\int_{\mathbb C^m}e^{-2|v|^2}\,dV(v)$，由支配收敛得到。横向频率对 $\psi(t)e^{iNt}$ 是 $\widehat\psi(\lambda-N)$；由于 $\psi\ne0$，在 $|\lambda-N|\le R$（某固定 $R$）有非零固定 $L^2$ 质量，且 $N$ 足够大时此区间的 $|\lambda|\ge N/2$。故任意 $\gamma\ge0$ 有
$$
                              \|u_N\|_{H^\gamma}^2\ge c_\gamma N^{2\gamma}.
\tag{151.9}
$$

对 (149.1) 中的 $\bar L_j$ 求导，作用于 $e^{-N|z|^2}$ 和 $e^{iNt}$ 的两项抵消，仅剩 $\partial_{\bar z_j}\chi$ 项和 $-iz_j\psi'$ 项。$\partial\chi$ 的支撑离开原点，其平方积分为指数小量，而含 $z_j$ 的平方积分由同一变量代换给 $O(N^{-1})$。因此 $\sum_j\|\bar L_j u_N\|^2=O(N^{-1})$。反向 $L_j$ 的两个主项不抵消而相加为 $-2N\bar z_j$ 乘原函数，故 $\sum_j\|L_j u_N\|^2=O(N)$。由 (150.2)、(150.4) 的有界楔积与收缩，全部次数有 $Q_b(u_N)=O(N)$。结合 (151.9)，若试图把 (151.7) 的 $1/2$ 换为任何固定 $\gamma>1/2$ 并保持右端一次能量，则会推出 $N^{2\gamma}=O(N)$，矛盾。因此模型的半阶不可在这类统一能量估计中整体提高。

在 $q=0$ 时，由于 $\bar\partial_b^*$ 在零次形式上为零，$Q_b(u_N)=O(N^{-1})$。结合 $\|u_N\|$ 有界与任意 $\gamma>0$ 的 (151.9)，任何正阶数的同形估计都失败。最高次数 $q=m$ 则取共轭系数的序列 $\overline{u_N}$（保留最高反全纯楔积基，而非把形式类型共轭）；这时 $L_j$ 与原序列 $\bar L_j$ 对应，且 $\bar\partial_b$ 在最高次数为零，能量同样趋零。因此在端点次数，必须另行处理非零 CR 核或投影后的问题，不可直接沿用中间次数估计。

## 习题

<div data-mb-exercise="ch151-ex01">

**练习 151.1。** 取 $m=5,q=1$，求 (151.2) 中的 $c$、横向半阶估计系数和 (151.5) 中的水平能量上界系数。

</div>

<div data-mb-exercise="ch151-ex02">

**练习 151.2。** 对 Ch150 的场直接核对 $\|X_ju\|^2+\|Y_ju\|^2=2(\|L_ju\|^2+\|\bar L_ju\|^2)$，并从 $m=2q$ 时的 (150.6) 独立验证 (151.4)。

</div>

<div data-mb-exercise="ch151-ex03">

**练习 151.3。** 从频率空间中的导数范数出发给出 (151.6)，并推导 $\int|\xi||\widehat v(\xi)|^2$ 的 Cauchy–Schwarz 上界（保留一致 Fourier 归一化）。

</div>

<div data-mb-exercise="ch151-ex04">

**练习 151.4。** 对 (151.8) 用 $z\mapsto v/\sqrt N$ 计算其 $L^2$ 范数的极限和 $\|z_j u_N\|^2$ 的数量级。由此推导 $L_j$ 中主项能量为 $O(N)$。

</div>

<div data-mb-exercise="ch151-ex05">

**练习 151.5。** 在端点 $q=0$，验证 (151.8) 中 $\bar L_j$ 的主项恰抵消，并结合横向频移证明任意 $\gamma>0$ 的类似 (151.7) 估计不可能成立。

</div>

[本章习题解答](SOLUTIONS.md#第一百五十一章)
