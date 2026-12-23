# 第十五章　五维以上的方差密度与正则凝聚窗口

在四维，少掉最低模式还不够，方差密度在能量零点仍有对数发散。再多一个维度，零点奇异性就可以积分；参考分布恢复体积量级的方差。但这仍只是激发态的参考分布。在离饱和点只有一个标准差的窗口内，固定总粒子数会截掉正态曲线的一大块，留下的凝聚量不是一个未截断的正态变量。

## 15.1 五维以上：把方差除以体积

用 $d$ 表空间维数，保留 $a_L,B_L$ 为激发态参考和 $S_L$ 的均值和标准差，$\gamma>0$ 与 §14.1 相同。

**定理 15.1（高维方差密度）。** 若 $d\ge5$，则
$$
\frac{B_L^2}{L^d}\longrightarrow
\sigma_d^2=\int_{\mathbb R^d} v(\gamma|x|^2)\,dx
=\left(\frac{\pi}{\gamma}\right)^{d/2}\sum_{\ell\ge1}\ell^{1-d/2},
\qquad
\frac{S_L-a_L}{B_L}\ \Longrightarrow\ \mathcal N(0,1).
$$

**证明。** 在离零且有界的区域，方差和除以 $L^d$ 是普通 Riemann 和。零点附近用 $v(u)\le u^{-2}$。若 $0<\|j\|_\infty\le\delta L$，第 $k$ 壳的点数为 $O(k^{d-1})$，故这部分和不超过 $C L^{4-d}\sum_{k\le\delta L} k^{d-5}\le C'\delta^{d-4}$；当 $\delta L<1$ 时和为空。积分在零点附近有同阶界。无穷远由 $v(u)\le C e^{-u}$ 控制：例如在 $|j|\ge RL$ 上，把 $e^{-\gamma|j|^2/L^2}$ 拆成两个同因子，一个不超过 $e^{-\gamma R^2/2}$，另一个在全格点的总和为 $O(L^d)$。所以可同时放开内外截断。由 $v(u)=\sum_{\ell\ge1}\ell e^{-\ell u}$，对非负积分换序，再积分每项高斯函数，得到右式。

沿用第十四章的单模式三阶界，在 $0<|j|\le L$ 按壳分层，外侧仍用高斯尾，得到
$$
\sum_{j\ne0}\mathbb E|X_{j,L}|^3
\le C\left(L^6\textstyle\sum_{1\le k\le L} k^{d-7}+L^d\right).
$$
$d=5$ 时右端为 $O(L^6)$，$d=6$ 为 $O(L^6\log L)$，$d\ge7$ 为 $O(L^d)$。各自除以 $B_L^3$，由 $B_L^2/L^d\to\sigma_d^2>0$ 知比值趋零。第十四章末尾的无穷行特征函数证明即给正态极限。

## 15.2 移动的截断界决定正则分布

以下 $d\ge4$，$B_L$ 取实际标准差，包含四维的对数。以 $n_L$ 为固定粒子数，$N_0$ 为基态占据，置 $\lambda_L=(n_L-a_L)/B_L$。第五章的正则表示来自一个简单事实：对任何总粒子数不超过 $n_L$ 的激发态配置，基态恰有唯一补法，且零能量给相同权重。因此正则分布就是激发态参考分布条件在 $S_L\le n_L$，再令 $N_0=n_L-S_L$。设 $\Phi,\phi$ 分别是标准正态的分布函数和密度。

**定理 15.2（高维正则窗口）。** 若 $\lambda_L\to\lambda\in\mathbb R$，则
$$
\frac{N_0}{B_L}\ \Longrightarrow\ W_\lambda,\qquad
\mathbb P(W_\lambda>t)=\frac{\Phi(\lambda-t)}{\Phi(\lambda)}
\quad(t\ge0).
$$
其均值和方差也分别收敛到下列值（方差按 $B_L^2$ 缩放）：
$$
\mathbb EW_\lambda=\lambda+r_\lambda,\qquad
\operatorname{Var}W_\lambda=1-\lambda r_\lambda-r_\lambda^2,\qquad
r_\lambda=\phi(\lambda)/\Phi(\lambda).
$$
若 $\lambda_L\to+\infty$，则 $(N_0-(n_L-a_L))/B_L$ 在正则分布下趋于标准正态。

**证明。** 参考变量 $Y_L=(S_L-a_L)/B_L$ 趋于标准正态 $G$。若 $\lambda_L\to\lambda$，截断事件概率趋于 $\Phi(\lambda)>0$，因为可先将移动的阈值夹在 $\lambda\pm\varepsilon$ 间再用连续性。对 $t\ge0$，$N_0/B_L>t$ 对应 $Y_L<\lambda_L-t$，此事件包含在截断事件内；分子按同一夹逼趋于 $\Phi(\lambda-t)$。所以极限是 $\lambda-G$ 条件在 $G\le\lambda$ 的分布。

要取前两矩，注意 $\mathbb EY_L^2=1=\mathbb EG^2$。由有界连续函数 $y\mapsto\min(y^2,R^2)$ 的期望收敛，$\mathbb E(Y_L^2-\min(Y_L^2,R^2))$ 的极限是对应的正态尾差，随 $R\to\infty$ 消失；这控制了 $|Y_L|>2R$ 的二阶矩尾部。有限 $\lambda$ 时，除以截断事件概率不会破坏这个尾控，所以可取条件的两矩。直接分部积分给 $\int_{-\infty}^{\lambda}g\phi(g)dg=-\phi(\lambda)$、$\int_{-\infty}^{\lambda}g^2\phi(g)dg=\Phi(\lambda)-\lambda\phi(\lambda)$，得到公式。若 $\lambda_L\to+\infty$，Chebyshev 界使被排除的概率趋零，条件对有界测试函数的影响也趋零；中心化基态变量就是 $-Y_L$，极限仍为标准正态。

这些尺度以有限盒的 $a_L$ 为中心。用 $\rho_{\rm c}L^d$ 代替它，须另行知道差值比 $B_L$ 小；仅知道二者在体积尺度下一致，不足以确定临界窗口内的截断位置。

## 习题

<div data-mb-exercise="ch15-ex01">

**练习 15.1。** 对 $d\ge3$，将逸度 $z$ 对应的连续粒子密度记为 $\rho(z)=(\pi/\gamma)^{d/2}\sum_{\ell\ge1}z^\ell/\ell^{d/2}$，$0<z<1$。求 $z\uparrow1$ 时 $\rho'(z)$ 的极限，并解释它与方差密度的关系。

</div>

<div data-mb-exercise="ch15-ex02">

**练习 15.2。** 分别写出四维和五维正则窗口的粒子数尺度与密度尺度，比较哪一个密度窗口更窄。

</div>

<div data-mb-exercise="ch15-ex03">

**练习 15.3。** 取 $\lambda=0$。求基态归一占据的极限密度、均值和方差，说明截断后为什么不再以零为均值。

</div>

<div data-mb-exercise="ch15-ex04">

**练习 15.4。** 假设在正则模型中 $n_L/L^d\to\rho>\rho_{\rm c}$。用第五章的 $a_L/L^d\to\rho_{\rm c}$ 验证定理 15.2 的无截断极限，并说明哪一项是正确的中心。

</div>

<div data-mb-exercise="ch15-ex05">

**练习 15.5。** 若另行证明 $(a_L-\rho_{\rm c}L^d)/B_L\to b$，而 $(n_L-\rho_{\rm c}L^d)/B_L\to c$，极限尾函数应写什么？为什么一般不能直接填 $c$？

</div>

[本章习题解答](SOLUTIONS.md#第十五章)
