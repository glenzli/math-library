# 第二十三章　不算整张点图的归一常数，也能估局部排斥

果园里实际种下多少棵树，离得近的树对有多少，都能从一张图数出来；难的是把所有可能的点图拿来求一次归一常数。上一章的加点等式允许换个做法：把实测点贡献的一份分数，和在窗口空位上积分得到的一份分数相减。正确模型下，这两份账的期望恰好抵消。若窗口积分也贵，还可以在窗内另外撒一批虚拟点，得到一个可计算的比较规则，尤其需要区分的是：得分无偏并不等于这些点的分类标签彼此独立。

## 23.1　先从加点强度写出估计方程

设 $W$ 与[上一章](22_finite_gibbs_papangelou_and_gnz_identity.md)相同，比较一族布局支持不随参数变化的点过程。已知哪些配置与插入位置满足硬约束；在允许插入处，加点强度是
$$
\gamma_\theta(x,\eta)=\exp(\theta^{\mathsf T}t(x,\eta)),
$$
其中 $\theta\in\mathbb R^p$（可以另有限制）、$t$ 是已知统计向量；在禁止的位置置 $\gamma_\theta=0$。对每个固定有限配置假定 $t(x,\eta)$ 在窗内有界，从而下面的积分可在参数上作局部微分。例如软排斥势 $b\,\mathbf1_{\{\|x-y\|\le h\}}$ 的统计向量可取 $(1,\text{已有近邻数})^{\mathsf T}$，参数是 $(\log z,-b)^{\mathsf T}$。求和时要先把实际的点删掉，不能让该点把自己也算进近邻。

**定义 23.1（点过程伪似然）。** 对一张观测 $\eta$，置
$$
\ell_{\rm P}(\theta)=
\sum_{x\in\eta}\log\gamma_\theta(x,\eta\setminus\{x\})
-\int_W\gamma_\theta(u,\eta)\,du .
\tag{23.1}
$$
对于准许的观测图，实际点项对应的插入都为正。硬约束位置上的积分项为零。此处没有减去整张点图的 $\log Z(\theta)$；除 Poisson 等特殊情况外，$\ell_{\rm P}$ 不等于完整图似然。

**定理 23.2（零期望得分与凹性）。** 令 $U_{\rm P}(\theta)$ 为 (23.1) 的梯度。则
$$
U_{\rm P}(\theta)=\sum_{x\in\eta} t(x,\eta\setminus\{x\})
-\int_W\gamma_\theta(u,\eta)t(u,\eta)\,du,
\qquad
\nabla^2\ell_{\rm P}(\theta)=-\int_W\gamma_\theta\,tt^{\mathsf T}\,du .
\tag{23.2}
$$
若实际律的加点强度为 $\gamma_{\theta_0}$，且 $\mathbb E_{\theta_0}\int_W\gamma_{\theta_0}\|t\|<\infty$，则 $\mathbb E_{\theta_0}U_{\rm P}(\theta_0)=0$。对每张图，目标是凹的；其 Hessian 严格负定当且仅当没有非零 $v$ 使 $v^{\mathsf T}t=0$ 在几乎所有允许插入处成立（用 $\gamma_\theta\,du$ 加权理解此条件）。

**证明。** 在固定的允许区域内，指数函数的梯度是 $\gamma_\theta t$，Hessian 是 $\gamma_\theta tt^{\mathsf T}$。禁止区域的函数恒为零，导数也为零；固定配置上统计量有界，故局部支配可将求导移入积分。观察项关于参数线性，得到 (23.2)。对真参数的每个坐标，用 (22.4) 分别处理正、负部分，积分条件保证两端可减，便得到零期望。最后，对 Hessian 取 $v$ 的二次型，等于 $-\int_W\gamma_\theta|v^{\mathsf T}t|^2$，给判据。凹性不承诺存在有限最大点；得分无偏也不承诺方程的随机解是无偏估计量。

## 23.2　用独立虚拟点替代窗口积分

令 $\mathcal D$ 是独立于实际点图的 Poisson 虚拟点，窗内已知强度 $\rho(u)>0$ 可积。对实际点先删本人再评估强度，对虚拟点则直接看原图，定义
$$
\begin{aligned}
\ell_{\rm L}(\theta)
={}&\sum_{x\in\eta}
\log\frac{\gamma_\theta(x,\eta\setminus\{x\})}
{\gamma_\theta(x,\eta\setminus\{x\})+\rho(x)}\\
&+\sum_{u\in\mathcal D}\log
\frac{\rho(u)}{\gamma_\theta(u,\eta)+\rho(u)} .
\end{aligned}
\tag{23.3}
$$
这个形式像一条带已知偏移量 $-\log\rho$ 的 logistic 目标。在虚拟点不允许插入的位置，第二种对数等于零。

**命题 23.3（虚拟点得分的无偏恒等式）。** 令 $\gamma,t$ 各自在其实际或虚拟项所用点图上评估。则
$$
U_{\rm L}(\theta)=
\sum_{x\in\eta}\frac{\rho(x)}{\gamma+\rho(x)}t
-\sum_{u\in\mathcal D}\frac{\gamma}{\gamma+\rho(u)}t .
\tag{23.4}
$$
在定理 23.2 的真模型与可积条件下，对实际点图和虚拟点同时取期望，$\mathbb E_{\theta_0}U_{\rm L}(\theta_0)=0$。

**证明。** 对 (23.3) 逐项求导得 (23.4)。给定 $\eta$，按[第三章](03_campbell_integral_variance.md)的 Poisson 求和公式，第二项的期望是 $\int \rho\,\gamma t/(\gamma+\rho)$。对第一项使用 GNZ 等式，恰得到同一个积分再对真实图取期望。上界 $\rho/(\gamma+\rho)\le1$ 使真模型下的可积性从定理 23.2 的假定延续过来。两项抵消依赖的是点图的加删点关系，并没有把实际点视为给定虚拟点后的一组独立 Bernoulli 标签；不能因此直接套独立 logistic 的标准误差。

## 23.3　虚拟点加密时，哪一项趋回原来的积分

**命题 23.4（固定图、固定参数时的密集虚拟点极限）。** 固定允许的图 $\eta$ 与候选 $\theta$。在 (23.3) 改用 $\rho_m=m\rho_0$，其中 $\rho_0$ 可积且在窗内有正下界，令 $m\to\infty$。则 $U_{\rm L}(\theta)$ 依给定图后虚拟点随机性的均方意义收敛到 $U_{\rm P}(\theta)$。

**证明。** 真实点项只有有限项，每条的 $\rho_m/(\gamma+\rho_m)$ 趋于一。虚拟点和的条件期望为 $\int_W \rho_m\gamma t/(\gamma+\rho_m)$，由有界性与支配收敛趋于 $\int_W\gamma t$。按 Poisson 随机和的方差公式，该向量对条件均值的平方偏差期望是
$$
\int_W \rho_m\left(\frac{\gamma}{\gamma+\rho_m}\right)^2\|t\|^2\,du
\le \frac1m\int_W \frac{\gamma^2\|t\|^2}{\rho_0}\,du.
$$
固定图上右端有限且趋零，所以均方收敛。这里只比较给定参数下的得分，没有证明对整个参数域的一致逼近，也没有自动得到估计量的渐近方差。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1（只有截距时，图上没点怎么办）。** 取 $\gamma_\theta=e^\theta$ 恒定，窗口体积为 $L$。求 (23.1) 的最大点；在边界情形 $N=|\eta|=0$，说明是否存在有限最大点及其含义。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2（每个实测点对为什么算两遍）。** 令 $t(u,\eta)=(1,n_h(u,\eta))^{\mathsf T}$，其中 $n_h$ 数距离不超过 $h$ 的已有点。设 $A_h(\eta)$ 是图上这类无序点对数。将两维伪得分的观察项写成 $N,A_h$，并写出完整的两维得分。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3（同一张图能否估两个方向）。** 对前题的统计向量，给出一个足以使 Hessian 严格负定的关于允许插入处近邻数的条件；若几乎处处近邻数恒为 $k$，给出未被 Hessian 识别的一个方向。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4（截距与虚拟点计数）。** 设真实点与虚拟点的候选强度分别为常数 $\lambda=e^\theta,\rho>0$。观测 $N>0$ 个实际点和 $D>0$ 个虚拟点。最大化 (23.3) 得到什么 $\widehat\lambda$？在什么计数条件下它与 (23.1) 的结果相同？

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5（算出密集虚拟点的误差）。** 取 $|W|=1$，实际图固定只有两个点，只有截距，候选 $\lambda=3$，虚拟点强度为常数 $m$。求相对于虚拟点随机性的 $U_{\rm L}$ 的条件均值和方差，和固定图的伪得分比较。

</div>
