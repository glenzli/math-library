# 第十七章　路径一跳跨过一段，伊藤公式还能只算导数吗

把设备的状态平方，可能比状态本身更能反映损耗。状态平时受小而连续的扰动，伊藤公式会从二阶导数补上一份方差账；但一次突发重置可以把状态从原位直接送回零，沿途没有留下任何观测。如果把这次改变也只用起点附近的导数来算，就会漏掉跳幅带来的变化。本章把连续的变化与有限个跳分开，并从结果中读出含跳系统的短时生成元。

## 17.1　沿连续段用伊藤公式，遇到跳就算实际的变化

沿用[第十六章](16_compensated_poisson_stochastic_integrals.md)的有限强度标记 Poisson 测度 $N$，并在同一滤过下用 Brownian 运动 $B$。设 $b_s,\sigma_s,\gamma(s,z)$ 为有界可预测过程（$\gamma$ 还可测于标记），令
$$
X_t=X_0+\int_0^t b_s\,ds+\int_0^t\sigma_s\,dB_s
       +\int_{(0,t]\times E}\gamma(s,z)\,\widetilde N(ds,dz).
$$
本章先取实值 $X$、$f\in C^2(\mathbb R)$ 且 $f',f''$ 有界。记 $\Delta_f(x,h)=f(x+h)-f(x)$。那么
$$
\begin{aligned}
f(X_t)-f(X_0)
={}&\int_0^t f'(X_{s-})\sigma_s\,dB_s\\
&+\int_{(0,t]\times E}\Delta_f(X_{s-},\gamma(s,z))\,\widetilde N(ds,dz)\\
&+\int_0^t\Bigl[
       b_s f'(X_{s-})+\tfrac12 \sigma_s^2 f''(X_{s-})\\
&\hspace{2em}+\int_E\bigl(\Delta_f(X_{s-},\gamma(s,z))
               -f'(X_{s-})\gamma(s,z)\bigr)\nu(dz)\Bigr]\,ds .
\end{aligned}
\tag{17.1}
$$

证明先把 $X$ 的 Poisson 部分换成实际跳和减掉连续补偿。固定有限时间，几乎必然只有有限个跳；每两个到达时刻之间，连续段的漂移为 $b_s-\int_E\gamma(s,z)\nu(dz)$，扩散系数仍是 $\sigma_s$。对这些停时区间应用[连续路径的伊藤公式](07_ito_formula_for_continuous_ito_processes.md)，在下一个到达处先取左端状态，再补上实际跳差 $f(X_{T_i-}+\gamma(T_i,Z_i))-f(X_{T_i-})$。累加以后，跳差是对 $N$ 的积分。加减该跳差的补偿 $\int\Delta_f\,ds\,\nu$，与连续段中已经扣掉的 $f'\int\gamma\,d\nu$ 合并，正好给 (17.1)。

有界性确保 Brownian 被积函数平方可积；跳差不超过 $\|f'\|_\infty|\gamma|$ 的绝对值，故补偿跳积分也平方可积。它们都是零均值鞅。用真的总跳差，而不是只把跳幅平方乘上二阶导数，这个等式对大跳也成立。多项式、复指数等测试函数可分别处理：复指数拆成实部虚部；对无界导数的多项式先在有限范围停住，若要取期望，再检查相应矩而不能直接沿用有界论证。

## 17.2　同一过程，写成补偿形式和原跳形式

例：$X_t=x+\mu t+\sigma B_t+aN_t$，其中普通 Poisson 时钟的速率为 $\lambda$，跳幅固定为 $a$。把过程写成补偿形式时，漂移系数应改为 $b=\mu+\lambda a$，因为 $aN_t=a(N_t-\lambda t)+\lambda at$。于是 (17.1) 中漂移项合为
$$
\mu f'(x)+\tfrac12\sigma^2 f''(x)+\lambda[f(x+a)-f(x)] .
$$
若输入本来就是 $x+\mu t+\sigma B_t+a(N_t-\lambda t)$，则应在最后一个方括号里**再减** $a f'(x)$，因为该形式的 $\mu$ 已是扣去平均跳跃后的漂移。选哪一个写法都可以，但相同的漂移符号不能在两个写法里混用。

## 17.3　从短时平均读生成元

设过程具有时间齐次 Markov 律，且 $b_s=b(X_{s-})$、$\sigma_s=\sigma(X_{s-})$、$\gamma(s,z)=\gamma(X_{s-},z)$。本节假定这些系数有界，$b,\sigma$ 连续，$\gamma(\cdot,z)$ 对 $\nu$ 几乎处处的 $z$ 连续；不在这里证明一般跳方程的存在性。定义
$$
(\mathcal Af)(x)= b(x)f'(x)+\tfrac12\sigma(x)^2f''(x)
+\int_E\!\left[f(x+\gamma(x,z))-f(x)-f'(x)\gamma(x,z)\right]\nu(dz).
$$
把 (17.1) 取期望得
$\mathbb E_x f(X_t)-f(x)=\mathbb E_x\int_0^t(\mathcal Af)(X_{s-})\,ds$。
括号内的函数有界并连续；跳积分部分的连续性来自 $\nu$ 有限和支配收敛。由路径在零处右连续，再把期望除以 $t$ 并令 $t$ 降至零，得到
$$
\lim_{t\downarrow0}\frac{\mathbb E_x f(X_t)-f(x)}t=(\mathcal Af)(x).
$$
这和[连续扩散的生成元](12_diffusion_semigroup_and_generator.md)有同样的短时意义，只是最后一项会比较两处可能相距很远的状态。除非另有小跳近似的参数与误差控制，不能用某个加入扩散系数的二阶导数直接替代这一项。

## 习题

<div data-mb-exercise="ch17-ex01">

**17.1** $X_t=x+a(N_t-\lambda t)$，其中 $N_t$ 是速率 $\lambda$ 的 Poisson 计数。用 $f(x)=x^2$ 的实际跳差和矩存在性，求 $\mathbb E X_t^2$；再由 Poisson 方差复核。

</div>

<div data-mb-exercise="ch17-ex02">

**17.2** 对 $X_t=x+\mu t+\sigma B_t+aN_t$ 与 $X'_t=x+\mu t+\sigma B_t+a(N_t-\lambda t)$，分别写生成元，算出对测试函数 $f(x)=x$ 的作用。这里线性函数的期望容易直接检验。

</div>

<div data-mb-exercise="ch17-ex03">

**17.3** 设 $X_t=x+\sigma B_t+a(N_t-\lambda t)$。利用对复指数的生成元求 $\mathbb E e^{iu(X_t-x)}$，再用 Brownian 运动与 Poisson 时钟独立时的分布乘积复核。

</div>

<div data-mb-exercise="ch17-ex04">

**17.4** 跳幅 $+a,-a$ 的强度各为 $\lambda/2$，没有其他噪声或漂移。求生成元作用于 $f(x)=\cos(ux)$ 的结果；若用每单位时间方差相同的 Brownian 运动替代，二者作用一般相同吗？

</div>

<div data-mb-exercise="ch17-ex05">

**17.5** 设备读数从 $x\ge0$ 出发，两次事件之间以速度 $-cX$ 衰减（$c>0$），速率 $\lambda$ 的事件把读数立即重置为零。求原跳写法的生成元与 $\mathbb E_x X_t$，并指出生成元中哪一项不涉及局部导数。

</div>
