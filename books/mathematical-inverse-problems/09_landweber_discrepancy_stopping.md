# 第九章　残差够小就停，能否替代事先知道真解的光滑度

计算时能看见的是残差及噪声预算，看不见的是迭代解离真解有多远。上一章先根据真解的源条件估算步数，这在分析上很干净，却把未知光滑度交给了选择参数的人。本章改用一个可以从数据读取的门槛：第一次把残差降到噪声预算的一定倍数时便停下来。它是否有效要检查两个方向：停得早会不会剩下太多没恢复的真信号，停得晚会不会已经把太多噪声放大。两条控制恰好分别来自停止时和停止前一步的残差。

## 9.1 先确保能停，不要求数据严格可解

沿用第八章的 Landweber 迭代，真数据 $y^\dagger=Ax^\dagger$、$x^\dagger$ 为最小范数解。已知 $\|y^\delta-y^\dagger\|\le\delta$，假设 $\delta>0$。固定 $\tau>1$，定义 **Morozov 差异停止规则**
$$
k_\delta=\min\{k\ge0:\|y^\delta-Ax_k^\delta\|\le\tau\delta\}.
\tag{9.1}
$$
有时一开始 $k=0$ 就通过。这不是失败；它表示以当前噪声尺度无法要求从这些读数恢复非零成分。

**命题 9.1（停步存在；精确残差的夹逼）。** 式（9.1）的停步总是有限。若记 $e_k=x^\dagger-x_k$，则
$$
\|A e_{k_\delta}\|\le(\tau+1)\delta,\qquad
\|A e_{k_\delta-1}\|>(\tau-1)\delta\quad(k_\delta\ge1).
\tag{9.2}
$$

**证明。** 由式（8.2），带噪残差为 $(I-\omega T)^k y^\delta$。同样的奇异分解表示，它在每个正奇异方向上的系数趋零且不过初始系数大小；在 $\ker A^*=(\overline{\operatorname{ran} A})^\perp$ 上保持不变。因此残差强收敛到 $y^\delta$ 在 $\ker A^*$ 上的投影。真数据的这一投影为零，故极限范数至多 $\delta<\tau\delta$，保证有限停步。因为 $I-\omega T$ 的谱在 $[0,1]$，精确残差 $(I-\omega T)^k y^\dagger=A e_k$ 与带噪残差的差范数始终不超过 $\delta$。在停止时，带噪残差不大于 $\tau\delta$，在停止前一步则严格大于 $\tau\delta$；用三角不等式分别给出式（9.2）。后一条没有假设停步刚好落在门槛上。

## 9.2 没有源条件，也能在噪声变小时收敛

**定理 9.2（差异停止下的一致性）。** 对每份精确数据 $y^\dagger$ 和相应最小范数解 $x^\dagger$，任取满足噪声预算的观测，式（9.1）给
$$
\|x_{k_\delta}^\delta-x^\dagger\|\longrightarrow0
\qquad(\delta\downarrow0).
\tag{9.3}
$$

**证明。** 对任一趋零的噪声序列，先看那些停步趋于无穷的子序列。由精确迭代的收敛性，$\|e_{k_\delta}\|\to0$。还需控制 $\delta\sqrt{k_\delta\omega}$，不能仅凭 $\delta$ 小或 $k_\delta$ 大就下结论。对 $j\to\infty$，
$$
\sqrt{j\omega}\,\|A e_j\|\longrightarrow0 .
\tag{9.4}
$$
理由是第 $\ell$ 个奇异坐标上的乘子为 $\sqrt{j\omega\lambda_\ell}(1-\omega\lambda_\ell)^j$，它对每个固定正 $\lambda_\ell$ 趋零，且被 $\sup_{v\ge0}\sqrt v\,e^{-v}<\infty$ 一致控制。乘以 $x^\dagger$ 的各个系数并在平方和中用支配收敛即得式（9.4）。在 $j=k_\delta-1$ 用式（9.2）的严格下界，得到
$\delta\sqrt{k_\delta\omega}\le(\tau-1)^{-1}\sqrt{k_\delta\omega}\|A e_{k_\delta-1}\|\to0$，其中 $k_\delta/(k_\delta-1)\to1$。式（8.3）给噪声误差也趋零。

若一条子序列的停步有界，留取固定的某个值 $k$ 作为再子序列。由式（9.2），固定的精确残差 $\|A e_k\|$ 必为零；又 $x_k,x^\dagger$ 都在 $(\ker A)^\perp$，便有 $e_k=0$。这时式（8.3）的噪声误差同样趋零。每个反例式的误差不趋零子序列都可再分到上述两类之一，均矛盾，故得式（9.3）。这样既涵盖精确迭代有时有限步已求出解的情形，也不需武断地预设 $k_\delta\to\infty$。

## 9.3 源条件存在时，后验步数自动给出正确幂次

**引理 9.3（从精确残差控制偏差）。** 对 $\nu>0$、$\theta=2\nu/(2\nu+1)$ 和任意 $v\in X$，
$$
\|S^\nu v\|
\le\|S^{\nu+1/2}v\|^\theta\,\|v\|^{1-\theta}.
\tag{9.5}
$$

**证明。** 在正奇异坐标中，若 $\alpha_j=\langle v,v_j\rangle$，则
$\lambda_j^{2\nu}|\alpha_j|^2=(\lambda_j^{2\nu+1}|\alpha_j|^2)^\theta(|\alpha_j|^2)^{1-\theta}$。对非负项求和，使用指数为 $1/\theta,1/(1-\theta)$ 的 Hölder 不等式后取平方根。算 $\|v\|$ 时还可包含核方向，这只会放宽右端。

**定理 9.4（差异规则的源速率）。** 若 $x^\dagger=S^\nu w$、$\|w\|\le R$，其中 $\nu>0,R>0$，写 $\theta=2\nu/(2\nu+1)$、$\kappa=\nu+1/2$。则由式（9.1）选取的停止解满足
$$
\|x_{k_\delta}^\delta-x^\dagger\|
 \le \left((\tau+1)^\theta+
     \left(\frac{C_\kappa}{\tau-1}\right)^{1/(2\kappa)}\right)
     R^{1-\theta}\delta^\theta+\delta\sqrt\omega ,
\quad C_\kappa=(\kappa/e)^\kappa.
\tag{9.6}
$$
对 $0<\delta\le R$，最后一项可吸收到同次幂的界中。规则不需要事先知道 $\nu,R$。

**证明。** 在停止时，令 $w_k=(I-\omega S)^k w$，有 $\|w_k\|\le R$，$e_k=S^\nu w_k$，且 $\|A e_k\|=\|S^{\nu+1/2}w_k\|$。式（9.5）和式（9.2）的前半部分给
$$
\|e_{k_\delta}\|\le R^{1-\theta}((\tau+1)\delta)^\theta .
$$
这控制了早停留下的偏差。再对任意 $k\ge1$，用第八章控制精确迭代偏差的同一标量估计，
$\|A e_k\|\le C_\kappa R(k\omega)^{-\kappa}$。带噪残差至多 $\|A e_k\|+\delta$，因此当
$k\omega\ge [C_\kappa R/((\tau-1)\delta)]^{1/\kappa}$ 时，一定满足停止门槛。这给第一次停步的上界（取右端除以 $\omega$ 的向上取整），从而
$$
\delta\sqrt{k_\delta\omega}
\le \delta\left[\frac{C_\kappa R}{(\tau-1)\delta}\right]^{1/(2\kappa)}
      +\delta\sqrt\omega .
$$
式（8.3）控制实际噪声项；再用 $1/(2\kappa)=1-\theta$ 与偏差相加，得式（9.6）。若 $k_\delta=0$，噪声项本来就是零，同一式给出的上界仍成立。选步只看 $\delta,\tau$ 与残差，而源条件只在解释所得误差速度时出现。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**练习 9.1。** 取 $A:\mathbb R\to\mathbb R^2$ 为 $Ax=(x,0)$，$\omega=1/2$，$y^\delta=(1,\delta)$，$\delta>0$。求残差范数，说明把式（9.1）中的 $\tau$ 设为一时会发生什么；再判断任意固定 $\tau>1$ 是否能停。

</div>

<div data-mb-exercise="ch09-ex02">

**练习 9.2。** 取 $A=\operatorname{diag}(1,1/2)$、$\omega=1$、$y^\delta=(0,1)$、$\delta=1/4$、$\tau=2$。求第一次停止的步数和输出。若真数据是 $(0,3/4)$，核对噪声预算并算参数误差。

</div>

<div data-mb-exercise="ch09-ex03">

**练习 9.3。** 在式（9.5）中，取 $v$ 只沿某一个正奇异方向。直接计算两边并说明为什么插值指数 $2\nu/(2\nu+1)$ 能把算子幂次恰好对齐，而不是随意选的比例。

</div>

<div data-mb-exercise="ch09-ex04">

**练习 9.4。** 若真解为零、全部观测噪声落在 $\ker A^*$，且 $\|y^\delta\|\le\delta$，式（9.1）在何时停止？若实际噪声范数为 $d_0>0$，却误把预算写成 $\delta<d_0/\tau$，同一规则会有什么不同？

</div>

<div data-mb-exercise="ch09-ex05">

**练习 9.5。** 取 $\ell^2$ 上的对角算子 $\sigma_j=1/j$（$j\ge1$），真解系数 $x^\dagger_j=1/(\sqrt j\,\log(j+1))$。证明它是 $\ell^2$ 中的真实可解信号，却不满足任意 $\nu>0$ 的源条件。差异停止的一致性和式（9.6）的幂次估计分别能否直接用在它身上？

</div>
