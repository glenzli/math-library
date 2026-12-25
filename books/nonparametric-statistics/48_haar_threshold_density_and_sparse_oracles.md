# 第四十八章　只在读得出信号的格子里细切

单独加深一个直方图，意味着所有位置都要一起多设一层方格。若只有某处出现一小块密度突变，其他地方付出的抽样噪声并不会帮忙看清那块突变。上一章把密度写成所在格的左右差，本章逐项比较这些差与它们的抽样误差：有足够证据的细节保留下来，接近噪声的细节先压为零。这样能够同时处理很多稀疏的局部形状，又不必事先知道具体哪些格会变。

## 48.1 先给同一批系数一个同时有效的误差条

沿用[第四十七章](47_haar_density_local_counts_and_multiscale_projection.md)的 Haar 系数、独立样本和密度上界 $M$；假定掌握一个可用的上界 $M$，不需要知道真实密度在哪一处取到它。级别 $j$ 的单次中心化读数 $Z=\psi_{j,k}(X)-\theta_{j,k}$ 满足 $\mathbb E Z=0$、$\mathbb E Z^2\le M$ 和 $|Z|\le B_j=2^{j/2+1}$。对 $x>0$ 置
$$
\eta_j(x)=\sqrt{\frac{2Mx}{n}}+\frac{2B_jx}{3n}.
$$
则 $\Pr(|\widehat\theta_{j,k}-\theta_{j,k}|>\eta_j(x))\le2e^{-x}$。为看清两项从哪里来，对 $0\le\lambda<3/B_j$，用 $\mathbb E|Z|^m\le M B_j^{m-2}$、$m!\ge2\cdot3^{m-2}$（$m\ge2$）展开指数级数：
$$
\log\mathbb E e^{\lambda Z}
\le \frac{M\lambda^2}{2(1-\lambda B_j/3)}.
$$
将 $\lambda=\varepsilon/(M+B_j\varepsilon/3)$ 代入独立样本和的 Chernoff 界，得到上侧概率不超过 $\exp[-n\varepsilon^2/(2(M+B_j\varepsilon/3))]$，对 $-Z$ 同理。取 $\varepsilon=\eta_j(x)$，平方后可见指数至少为 $x$。第一项来自方差预算，第二项控制一个读数在很细格上取较大值的影响。

选最高保留层 $J-1$。全体估计系数虽并不独立，却可并合其坏事件：以至少 $1-2(2^J-1)e^{-x}$ 的概率，同时对 $j<J$ 的每个格都有 $|\widehat\theta_{j,k}-\theta_{j,k}|\le\eta_j(x)$。下文称这个事件为好事件，并简记 $\eta_j=\eta_j(x)$。

## 48.2 硬阈值和「知道真值」的参照策略

定义硬阈值系数 $\widetilde\theta_{j,k}=\widehat\theta_{j,k}\mathbf1\{|\widehat\theta_{j,k}|\ge2\eta_j\}$，及带符号的估计
$$
\widetilde f=1+\sum_{j<J,k}\widetilde\theta_{j,k}\psi_{j,k}.
$$
若先知道真值，比较「估计这个系数」与「直接用零」两种选择，理想代价分别在 $\eta_j^2$ 与 $\theta_{j,k}^2$ 的尺度。看不到真值的硬阈值也可以追上这笔账的一定倍数。

**命题 48.1（逐样本的系数选择界）。** 在好事件上，
$$
\|\widetilde f-f\|_2^2
\le \sum_{j\ge J,k}\theta_{j,k}^2+
     9\sum_{j<J,k}\min\{\theta_{j,k}^2,\eta_j^2\}.
$$

**证明。** 保留时 $|\widehat\theta|\ge2\eta_j$，而经验误差不超过 $\eta_j$，所以 $|\theta|\ge\eta_j$，损失最多为 $\eta_j^2$。丢弃时损失恰为 $\theta^2$，同时 $|\theta|<3\eta_j$，故损失不超过 $9\min(\theta^2,\eta_j^2)$。把各系数误差平方相加，并补上本来就没有观测坐标的更细尾项，即得结论。$\square$

命题没有假定每个系数的风险恰在两项较小者处：这是整体保证，常数来自临界附近的小系数可能被丢弃，也可能留下。若要输出真正密度，按[第九章](09_orthogonal_series_density_and_projection.md)投影到「非负且积分为一」的集合，不会增加对真实密度的平方误差。阈值估计本身已经积分为一；这次额外投影只消除可能的负值。

## 48.3 不知道平滑程度时还能保证多少

取 $n\ge3$、$J=\lfloor\log_2(n/\log n)\rfloor$、$x=4\log n$，这样 $2^J\le n/\log n$。对 $j<J$，有 $\eta_j\le D_M\sqrt{\log n/n}$，其中可取 $D_M=\sqrt{8M}+16/3$。坏事件概率不超过 $2/n^3$。即使发生坏事件，阈值只会删除某些经验系数，故 $\|\widetilde f\|_2^2\le\|\widehat f_J\|_2^2\le2^J$，最后一界来自 $\|\widehat f_J\|_2^2=2^J\sum_k (N_{J,k}/n)^2$。再用 $\|f\|_2^2\le M$，坏事件贡献至多 $4(2^J+M)/n^3$。因此从命题得到完整的期望风险界
$$
\mathbb E\|\widetilde f-f\|_2^2
\le
\sum_{j\ge J,k}\theta_{j,k}^2+
9\sum_{j<J,k}\min\!\left\{\theta_{j,k}^2,D_M^2\frac{\log n}{n}\right\}
+\frac{4(2^J+M)}{n^3}.
$$
这里只用一个 $J$ 和一组事前固定的阈值，不以光滑度作输入。

若某个 $s>0$、$A>0$ 满足 $\sum_{j\ge m,k}\theta_{j,k}^2\le A\,2^{-2sm}$ 对整数 $m\ge0$ 成立，可将上式里的前 $m$ 层统统用方差项界住，后面的系数统统用真平方界住。对 $m\le J$，得到上界 $9D_M^2 2^m\log n/n+9A2^{-2sm}+4(2^J+M)/n^3$。选择 $2^m$ 在 $(n/\log n)^{1/(2s+1)}$ 的量级，便有
$$
\mathbb E\|\widetilde f-f\|_2^2
=O_{M,A,s}\!\left((\log n/n)^{2s/(2s+1)}\right).
$$
这里 $m$ 只用于事后证明上界，不是估计程序需要知道的参数。上一章证明 $0<s\le1$ 的全局 Hölder 密度满足这类尾和条件。这个简明阈值逐项消除假细节时付了对数代价，并没有证明每种光滑度下都取得无对数的最优常数。

## 48.4 单个局部突变为什么值得用不同的坐标

设 $j=\lfloor \frac12\log_2 n\rfloor$，取 $f_n=1+\theta\psi_{j,0}$、$\theta=2^{-j/2}/2$。这个密度非负、积分为一，且在所有位置介于 $1/2$ 与 $3/2$。只有一个非常数系数；对充分大 $n$，$j<J$，故阈值估计的风险至多为 $O(\log n/n)$。

比较任何固定分辨率的均匀直方图（分辨率可以随 $n$ 预先设定）。如果用 $J'\le j$，脉冲被平均掉，偏差平方至少为 $\theta^2=2^{-j}/4$。如果用 $J'\ge j+1$，信号能够表达，但必须让全区一起细切，方差为 $(2^{J'}-1-\theta^2)/n$，至少为 $2^j/n$（$j\ge1$）。按 $2^j$ 约为 $\sqrt n$，不论选哪一个固定层，风险都不能低于常数倍 $n^{-1/2}$。这个比较不声称所有数据后选层的方法都达到同一个下界；它揭示的是统一网格与局部稀疏系数在这个例子中的根本差异。

延伸阅读：Donoho、Johnstone、Kerkyacharian 与 Picard 的[小波阈值密度估计](https://doi.org/10.1214/aos/1032894451)研究了更广泛的光滑度和损失情形。本章专用 Haar 坐标和独立有界密度，保留了可手算的风险和阈值。

## 48.5 习题

<div data-mb-exercise="ch48-ex01">

**练习 48.1。** 在一个系数上 $\eta_j=0.02$。先取 $(\theta,\widehat\theta)=(0.031,0.050)$，再取 $(0.058,0.039)$。分别检查是否在好事件内，计算阈值对这个系数的平方损失，并与命题 48.1 的界比较。

</div>

<div data-mb-exercise="ch48-ex02">

**练习 48.2。** 用 $2^j\le n/\log n$ 和 $x=4\log n$，从 $\eta_j(x)$ 直接推出第 48.3 节给定的 $D_M$。为什么不任意取 $2^J=n^2$ 然后照搬同一个推导？

</div>

<div data-mb-exercise="ch48-ex03">

**练习 48.3。** 令 $f_n=1+(2^{-j/2}/2)\psi_{j,0}$，$j=\lfloor\frac12\log_2n\rfloor$。核对密度上界及其唯一的非常数系数。比较固定层 $J'=j$ 与 $J'=j+1$ 的两条精确风险，再用命题 48.1 写出阈值在好事件上的界。

</div>

<div data-mb-exercise="ch48-ex04">

**练习 48.4。** 分别对 $s=1/2$ 和 $s=1$，写出证明中选择的 $2^m$ 的量级和得到的期望风险阶。说明为什么不改动两类数据使用的估计器。

</div>

<div data-mb-exercise="ch48-ex05">

**练习 48.5。** 某次估计在前后半区间的值是 $-1/2,5/2$，真实密度是均匀分布。用非负归一的平方投影修正该估计，计算两种估计的平方误差。

</div>

[查看本章题解](SOLUTIONS.md#第四十八章)
