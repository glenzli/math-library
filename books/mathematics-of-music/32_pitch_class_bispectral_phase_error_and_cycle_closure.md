# 第三十二章　把一圈相位接起来，少量三点统计误差会怎样积累

上一章用全套三点统计证明了唯一性，但如果数据已有少量误差，直接说“理论上可确定”没有回答要紧的问题：最后哪些差别仍分得开？这里不用全部的双频索引，只取其中一条固定频率的切片。沿格点逐步接相位后，第一格与最后一格必须闭合。这个约束不只选出初始方向的有限歧义，也让累积误差在走完一圈时回到零。

## 32.1　一条切片足以把相位接成圈

沿用上一章的 $m,F,B_f$，假设总权正且所有 $F(k)\ne0$。记 $a_k=|F(k)|$、$u_k=F(k)/a_k$，于是 $u_0=1$。令
$$
     b_k=\frac{B_f(k,1)}{|B_f(k,1)|}=u_k u_1\overline{u_{k+1}},
     \qquad k=0,\ldots,m-1,
\tag{32.1}
$$
下标按模 $m$，亦写 $u_m=u_0$。相乘得到 $\prod_k b_k=u_1^m$，因为相邻相位在积里全部两两抵消。任选 $z$ 满足 $z^m=\prod_k b_k$，从 $v_0=1$ 递推
$$
                         v_{k+1}=v_k z\overline{b_k}.
\tag{32.2}
$$
这给 $v_m=1$。任何 $z$ 都是 $u_1$ 乘一个 $m$ 次单位根 $\zeta$，因此 $v_k=\zeta^k u_k$，而这一项恰是整格移调的 Fourier 因子。幅值可以另外存取，例如从双谱的零频行 $B_f(k,0)$ 得到。

## 32.2　闭合把共同偏差吸收到整圈平均

现读到的单位复切片记为 $\widetilde b_k$。设存在实角差 $\delta_k$ 满足 $\widetilde b_k=b_k e^{i\delta_k}$、$|\delta_k|\le\delta$，角用弧度计。把 $\widetilde b$ 代入相同算法：选任一 $\widetilde z$ 满足 $\widetilde z^m=\prod_k\widetilde b_k$，用 (32.2) 递推 $\widetilde v$。

**定理 32.1（每段相位偏移的闭合界）。** 存在某个 $m$ 次单位根 $\zeta$，使所有 $0\le k\le m$ 同时有
$$
    \widetilde v_k=\zeta^k u_k e^{iE_k},\qquad
    E_k=k\overline\delta-\sum_{j=0}^{k-1}\delta_j,\qquad
    |E_k|\le\frac{2k(m-k)}{m}\delta,\qquad
    \overline\delta=m^{-1}\sum_{j=0}^{m-1}\delta_j .
\tag{32.3}
$$

**证明。** 由乘积，$\widetilde z=u_1e^{i\overline\delta}\zeta$。连续用 (32.2) 并消去真值递推，给出等式。将 $k\overline\delta$ 按 $j<k$ 和 $j\ge k$ 分成两段，得到
$$
       E_k=\frac{k}{m}\sum_{j=k}^{m-1}\delta_j-\frac{m-k}{m}\sum_{j=0}^{k-1}\delta_j.
$$
两项的绝对值各不超过 $k(m-k)\delta/m$。这是一个实角误差界；若上界超过 $\pi$，它对最短圆弧距离已无额外约束，但仍是函数值误差的合法估计。$\square$

若原始读数是复数 $\widetilde B_k$，且 $|\widetilde B_k-B_f(k,1)|\le\varepsilon<|B_f(k,1)|$，则归一化有
$$
 \left|\frac{\widetilde B_k}{|\widetilde B_k|}-\frac{B_f(k,1)}{|B_f(k,1)|}\right|
      \le\frac{2\varepsilon}{|B_f(k,1)|}.
\tag{32.4}
$$
这是先把两个读数放到相同的分母 $|B_f(k,1)|$ 上相减，再用反三角不等式估计分母变化的结果。对夹角的主值 $\theta\in[-\pi,\pi]$，弦长 $2|\sin(\theta/2)|$ 至少为 $2|\theta|/\pi$；故有统一的正下界 $\mu\le\min_k|B_f(k,1)|$ 时，可取 $\delta=\min(\pi,\pi\varepsilon/\mu)$。只知道绝对读数误差而不知道离零还有多远，不能给这样的相位精度保证。

## 32.3　无时序音级集合的逐格误差

若另有幅值估计 $\widetilde a_k$，使 $|\widetilde a_k-a_k|\le\eta_k$，把 $\widetilde a_k\widetilde v_k$ 反变换并取实部，记所得为 $\widetilde f$。由于 $|e^{iE_k}-1|\le |E_k|$，对某一个共同移调 $h$，有
$$
  \max_x|\widetilde f(x)-f(x-h)|
    \le \frac1m\sum_{k=0}^{m-1}
           \left[\eta_k+a_k\,\frac{2k(m-k)}{m}\delta\right].
\tag{32.5}
$$
证明是每个 Fourier 系数的差由幅值误差 $\eta_k$ 与 $a_k$ 倍的相位误差相加控制，再按反变换权重 $1/m$ 求和。$f$ 实值，取实部不会增加这一差的绝对值。对指示函数，右边严格小于 $1/2$ 才能用阈值 $1/2$ 保证每格都判对；若右侧大于该阈值，只是这份充分证书没有通过，而不是已经证明重建必然错误。

## 习题

<div data-mb-exercise="ch32-ex01">

**32.1　根的选择只改变整格移调。** 对一套精确 $b_k$，在 (32.2) 里分别取 $z$ 和 $\zeta z$，其中 $\zeta^m=1$。求两套输出相位的关系，并核对它们都闭合。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　所有读数带同一个相位偏差。** 若各 $\delta_k=d$ 相同，求 $E_k$。为什么这里直接把每一步的最大误差加起来会严重高估？

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　哪种偏差能达到中途上界。** 取 $m=6$，令前三项 $\delta_j=-\delta$、后三项 $\delta_j=\delta$，其中 $0<3\delta<\pi$。求 $E_3,E_6$ 并检查 (32.3) 在 $k=3$ 是否取等。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　十二格中的一个验证数字。** 假设一组四音指示权满足本章的全谱非零条件，所有幅值误差至多 $1/20$，所有切片单位复数的角误差至多 $1/100$ 弧度。只用 $a_k\le4$ 与 (32.5) 判断能否保证正确的移调类。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　离零太近的读数为什么不能直接归一化。** 用一对非零复数，说明观测值的绝对差可以任意小而两条单位相位相反。若改知统一下界 $\mu>0$ 与绝对误差上界 $\varepsilon<\mu/2$，求本章可用的单位相位弦长与角误差上界。

</div>

[查看本章题解](SOLUTIONS.md#第三十二章)
