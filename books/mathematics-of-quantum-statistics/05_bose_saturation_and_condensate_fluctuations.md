# 第五章　玻色凝聚：激发态装满之后，粒子去哪了

单个玻色模式可以装任意多颗粒子，所以在有限盒里，无论给多大的目标粒子数，都能靠提高化学势来实现。盒子不断放大后，真正的问题变成每单位体积能装多少：如果把最低模式先拿开，其余低能模式即使都调到最大允许的化学势，也未必能承担全部密度。剩下的粒子会进入一个能量为零的模式。本章把这一拆分做在有限盒里，再取极限；这样既能看到临界维数，也能区分平均凝聚占据和某次抽样下的实际浓度。

## 5.1　先拿出最低模式，再取连续极限

只考虑上一章周期盒里的无相互作用玻色粒子，$\epsilon_j=\kappa|2\pi j/L|^2$，唯一基态 $j=0$ 的能量是零。写 $N_0$ 为基态占据，$N_{\mathrm{ex}}$ 为所有非零模式的粒子数，$N=N_0+N_{\mathrm{ex}}$。对固定 $\beta>0$，定义激发态的平均密度

$$
\rho_{\mathrm{ex},L}(\mu)
=\frac1V\sum_{j\in\mathbb Z^d\setminus\{0\}}
  \frac1{e^{\beta(\epsilon_j-\mu)}-1}\qquad(\mu\le0).
\tag{5.1}
$$

右端在 $\mu=0$ 处是合法的**仅激发态**配分平均：对固定 $L$，非零模式有严格正的最低能量，且高能尾为高斯。若把基态也算进去，则 $\mu=0$ 时玻色巨正则配分和发散，不能用这个参数定义全部模式的巨正则分布。

**定理 5.1（可容纳的最大激发态密度）。** 对固定 $\beta>0$，

$$
\rho_{\mathrm c}(\beta):=\lim_{L\to\infty}\rho_{\mathrm{ex},L}(0)
=\frac{1}{(2\pi)^d}\int_{\mathbb R^d}\frac{dk}{e^{\beta\kappa|k|^2}-1}
=\begin{cases}
\lambda_\beta^{-d}\zeta(d/2),&d>2,\\
+\infty,&d\le 2,
\end{cases}
\tag{5.2}
$$

其中 $\lambda_\beta=\sqrt{4\pi\beta\kappa}$，$\zeta(s)=\sum_{r\ge1}r^{-s}$ 在 $s>1$ 定义。

**证明。** 在 $k=0$ 附近，被积函数与 $|k|^{-2}$ 同阶，径向体积元带来 $|k|^{d-1}$，故可积性恰以 $d>2$ 为界。高能端有高斯尾。要把积分与离散和联系起来，令 $\delta=2\pi/L$。离开零点时，可用连续截断后应用引理 4.1。若 $d>2$，对 $0<|\delta j|\le r$ 用 $e^x-1\ge x$；按 $m=\|j\|_\infty\ge1$ 分层，该层点数为 $(2m+1)^d-(2m-1)^d\le C_d m^{d-1}$，且 $|j|\ge m$。故
$$
\delta^d\sum_{0<|\delta j|\le r}
\frac1{e^{\beta\kappa|\delta j|^2}-1}
\le C\delta^{d-2}\sum_{1\le m\le r/\delta}m^{d-3}
\le C' r^{d-2}.
$$
常数可依赖 $\beta,\kappa,d$，不依赖 $L$、$r$；$\delta>r$ 时和为空。积分的小球贡献同样至多为常数乘 $r^{d-2}$。先让 $L\to\infty$ 再让 $r\downarrow0$，得总和收敛到积分。若 $d\le2$，只保留离零点有正距离的一圈区域，Riemann 和便给出一个积分下界；再把圈的内半径缩到零，可将这个下界做得任意大，故离散和趋于无穷。最后展开 $(e^{\beta E}-1)^{-1}=\sum_{r\ge1}e^{-r\beta E}$，由非负项的单调收敛和上一章的能量积分，求得有限时的 $\lambda_\beta^{-d}\zeta(d/2)$。证毕。

$\rho_{\mathrm c}$ 不是说非零模式的占据数不能波动。它是这些模式在允许的化学势范围内，最大**平均占据密度**的极限。有限盒中总数仍可任意大，因为唯一的零模式未包含在这个极限里。

## 5.2　给定总平均密度时，基态接走多少

取一列正的目标平均数 $M_L$，且 $M_L/V\to\rho>0$。每个 $L$ 选 $\mu_L<0$ 使玻色巨正则平均粒子数等于 $M_L$。这样的 $\mu_L$ 存在且唯一：固定 $L$ 时，$\mathbb EN$ 关于 $\mu<0$ 连续且严格递增（可在任一闭的负化学势区间用共同的高斯上界），$\mu\to-\infty$ 时趋零，$\mu\to0^-$ 时零模式的平均占据发散。

**定理 5.2（固定平均密度的极限）。**
- 若 $\rho<\rho_{\mathrm c}(\beta)$，包括所有 $d\le2$ 的有限正密度，则 $\mu_L\to\mu_*<0$，其中上一章的连续玻色密度满足 $\rho_+(\beta,\mu_*)=\rho$；并有 $\mathbb EN_0/V\to0$。
- 若 $d>2$ 且 $\rho\ge\rho_{\mathrm c}(\beta)$，则 $\mu_L\to0^-$，$\mathbb EN_{\mathrm{ex}}/V\to\rho_{\mathrm c}(\beta)$，以及
$$
\frac{\mathbb EN_0}{V}\longrightarrow \rho-\rho_{\mathrm c}(\beta).
\tag{5.3}
$$
若 $\rho>\rho_{\mathrm c}(\beta)$，写 $\rho_0=\rho-\rho_{\mathrm c}(\beta)>0$，则还有 $\beta V|\mu_L|\to1/\rho_0$。

**证明。** 连续玻色密度在 $\mu<0$ 上严格递增且连续，由控制收敛，在 $\mu\to-\infty$ 时趋零；由单调收敛，在 $\mu\to0^-$ 时趋 $\rho_{\mathrm c}(\beta)$。因此在低于临界密度时有唯一的 $\mu_*<0$。取两侧相近而固定的负参数，上一章定理 4.2 的极限密度分别小于、大于目标极限 $\rho$。有限盒的密度对化学势单调，所以大盒的 $\mu_L$ 在这两个参数之间。缩小夹逼区间得 $\mu_L\to\mu_*$，零模式的均值则保持有界，除以 $V$ 后趋于零。

若 $\rho\ge\rho_{\mathrm c}(\beta)$，任何固定 $\mu'<0$ 的连续玻色密度都严格小于 $\rho$，故大盒中 $\mu_L>\mu'$，于是 $\mu_L\to0^-$。由单调性，
$$
\rho_{\mathrm{ex},L}(\mu')\le \rho_{\mathrm{ex},L}(\mu_L)
 \le \rho_{\mathrm{ex},L}(0).
$$
左边在 $L\to\infty$ 时趋于 $\rho_+(\beta,\mu')$（固定化学势时移除一个模式不影响密度），右边趋 $\rho_{\mathrm c}(\beta)$。先取大盒，再让 $\mu'\to0^-$，得激发态密度的极限。总平均密度减去激发密度，便得 (5.3)。最后若 $\rho_0>0$，令 $q_L=\mathbb EN_0/V$，用单模式公式
$$
-\beta\mu_L=\log\left(1+\frac1{Vq_L}\right).
$$
乘 $V$ 并用 $q_L\to\rho_0$ 得所述化学势尺度。证毕。

**例 5.3（把临界密度换成临界温度）。** 若固定 $d>2$ 和 $\rho$，则解 $\rho_{\mathrm c}(\beta_{\mathrm c})=\rho$，得
$$
\beta_{\mathrm c}=\frac1{4\pi\kappa}
 \left(\frac{\zeta(d/2)}{\rho}\right)^{2/d}.
$$
低于临界温度即 $\beta>\beta_{\mathrm c}$ 时，基态平均数除以总平均数趋于 $1-(\beta_{\mathrm c}/\beta)^{d/2}$。这是平均值之比，还不是关于单次抽样的概率结论。

## 5.3　巨正则的基态密度并不集中

在 $\rho>\rho_{\mathrm c}(\beta)$ 的范围内，零模式仍是第三章的几何变量，均值为 $Vq_L$。于是
$$
\frac{\operatorname{Var}N_0}{V^2}=q_L^2+q_L/V\longrightarrow\rho_0^2 .
$$
更具体地，对 $t\ge0$，
$$
\mathbb P\!\left(\frac{N_0}{V}>t\right)
=\exp\!\left[\beta\mu_L(\lfloor Vt\rfloor+1)\right]
\longrightarrow e^{-t/\rho_0}.
\tag{5.4}
$$
因此基态密度收敛于**均值为 $\rho_0$ 的指数分布**，不是依概率趋于常数 $\rho_0$。这里是对总粒子数允许涨落、只调定平均数的巨正则模型。

与之相对的是激发态。对 $d>2$、合法的 $\mu\le0$（等号仍指只看激发模式），非零模式的均值 $m_j$ 都被第一激发间隙控制：
$$
m_j\le\frac1{\beta\epsilon_j}\le C L^2,\qquad
\operatorname{Var}N_{\mathrm{ex}}
 =\sum_{j\ne0}m_j(1+m_j)
 \le (1+CL^2)\sum_{j\ne0}m_j .
\tag{5.5}
$$
激发态的独立性与单模式方差给出等式；无限求和也合法，因为在每个固定 $L$，总均值和总方差有限，可从有限子集在 $L^2$ 中取极限。由于 $\sum_{j\ne0}m_j/V\le\rho_{\mathrm{ex},L}(0)$ 有界，式 (5.5) 除以 $V^2$ 便趋于零（$d>2$）。故在上一节的凝聚情形里 $N_{\mathrm{ex}}/V$ 依概率趋于 $\rho_{\mathrm c}(\beta)$；总密度 $N/V$ 则依分布趋于 $\rho_{\mathrm c}(\beta)$ 加上式 (5.4) 的指数变量。平均总数设成 $\rho V$，不能代替真正固定总粒子数。

## 5.4　固定粒子数后，激发态约束如何起作用

**定理 5.4（正则系综中的凝聚浓度）。** 在 $d>2$、$\rho>\rho_{\mathrm c}(\beta)$ 下，若固定整数粒子数 $n_L$，且 $n_L/V\to\rho$，则正则 Gibbs 分布满足
$$
\frac{N_0}{V}\ \xrightarrow{\mathbb P}\ \rho-\rho_{\mathrm c}(\beta),
\qquad
\frac{N_{\mathrm{ex}}}{V}\ \xrightarrow{\mathbb P}\ \rho_{\mathrm c}(\beta).
\tag{5.6}
$$

**证明。** 暂时把基态拿开，令 $\mathbb P_L^{\mathrm{ex}}$ 为全部激发态在 $\mu=0$ 时的独立占据分布。这是 (5.1) 所说明的合法概率。任取一个激发配置，在正则模型中可用当且仅当 $N_{\mathrm{ex}}\le n_L$。可用时，基态只能有 $n_L-N_{\mathrm{ex}}$ 颗粒子，且这些粒子只占同一个模式，只有一种占据数配置；因基态能量为零，它不给权重增加任何因子。故正则模型的激发态边缘恰是 $\mathbb P_L^{\mathrm{ex}}$ 条件在 $N_{\mathrm{ex}}\le n_L$ 上的分布，而非另取一组独立占据。

在未条件化的 $\mathbb P_L^{\mathrm{ex}}$ 下，定理 5.1 给出平均密度极限，式 (5.5) 给出方差除以 $V^2$ 趋零。因此 $N_{\mathrm{ex}}/V$ 依概率趋 $\rho_{\mathrm c}(\beta)$。由于 $n_L/V\to\rho>\rho_{\mathrm c}(\beta)$，条件事件的概率趋于一。条件化没有改变上述依概率极限：任一偏离事件的条件概率至多为其原概率除以条件事件概率。最后在正则系综 $N_0=n_L-N_{\mathrm{ex}}$，得到 (5.6)。证毕。

这就是两种系综在同一凝聚平均密度下可以有不同涨落的原因。证明只用在严格超临界密度；临界点处条件事件概率未必趋一，不能用这一段论证断言相同的涨落结论。本章讨论的是理想均匀气体，未加入粒子相互作用。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1（三维临界密度与凝聚比例）。** 对 $d=3$ 写出固定密度 $\rho$ 时的 $\beta_{\mathrm c}$。若 $\beta=2\beta_{\mathrm c}$，求基态粒子比例的极限：分别说明固定粒子数时的概率意义，以及巨正则下总平均数被固定时的平均意义。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2（二维激发容量怎样发散）。** 在 $d=2$ 固定 $\beta,\kappa$，证明 $\rho_{\mathrm{ex},L}(0)$ 随 $L$ 增大是 $\log L$ 量级，即最终夹在两个正数常量乘 $\log L$ 之间。可仍按 $\|j\|_\infty$ 分层，并在 $0\le x\le1$ 用 $x\le e^x-1\le(e-1)x$。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3（把凝聚份额分给几个简并基态）。** 假定有固定的 $r\ge1$ 个零能模式，激发能谱仍为 (4.1) 的 $j\ne0$ 部分。其余参数取 $\rho>\rho_{\mathrm c}(\beta)$ 的巨正则情形。设 $\rho_0=\rho-\rho_{\mathrm c}(\beta)$，求 $\beta V|\mu_L|$ 的极限，以及 $r$ 个零模式的总占据除以 $V$ 的极限分布、尺度化方差。

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4（激发态方差的更细维数依赖）。** 对不含基态的 $\mu=0$ 乘积分布，证明 $\operatorname{Var}N_{\mathrm{ex}}$ 在 $d=3$、$d=4$、$d\ge5$ 时分别为 $L^4$、$L^4\log L$、$L^d$ 的量级。把小波数的和与较大的波数部分分开，并说明上、下界为什么同阶。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5（正则激发态与乘积分布有多近）。** 在定理 5.4 的范围内，设 $A_L=\{N_{\mathrm{ex}}\le n_L\}$。证明 $\mathbb P_L^{\mathrm{ex}}(\,\cdot\mid A_L)$ 与 $\mathbb P_L^{\mathrm{ex}}$ 的总变差距离恰好是 $\mathbb P_L^{\mathrm{ex}}(A_L^c)$。用练习 5.4 给出三种维数下该距离的数量级上界；为何这不意味着正则系综与完整的巨正则系综在所有变量上有同样的极限？

</div>

**延伸阅读。** [Chatterjee 与 Diaconis 的论文](https://arxiv.org/abs/1306.3625)对理想玻色气体的正则系综进一步研究了凝聚涨落的极限分布。本章只证明周期盒中的密度集中及方差估计，不把它们当成正则涨落极限定理。
