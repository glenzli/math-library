# 第四十章　把连续周期扩散切成独立完成绕行的片段，平均流、扩散方差和方向对称性怎样统一

第三十九章求出了从一个起点相位出发、首次完成正或反一个周期的停时与方向，证明两者独立。因为完成后回到相同的圆周相位，接下来的一段扩散具有同样概率法，并且与之前的段独立。这使连续过程可以在完成绕行时刻切分成更新奖励过程。本章从该结构重新推出长时间平均速度和中心极限，并进一步得到任意固定时间内完成绕行计数的精确方向对称式。未完成的一圈仍有位置余项，不能把完成计数与真实连续位移混为同一个变量。

## 40.1　完成时刻与独立刷新

沿用第三十九章的实轴周期扩散，固定起点 $x_0$。定义递归的完成时刻、持续时间和方向
$$
 T_0=0,\quad
 T_{n+1}=\inf\{t\ge T_n:\ |X_t-X_{T_n}|=L\},\quad
 \tau_{n+1}=T_{n+1}-T_n,\quad J_{n+1}=(X_{T_{n+1}}-X_{T_n})/L .
 \tag{40.1}
$$
每段时间几乎必然正且有限，方向取 $\pm1$，由归纳 $X_{T_n}=x_0+L\sum_{i=1}^n J_i$。所以每个完成时刻位于起点相位的某个整数周期平移。

**命题40.1（独立同分布的更新片段）。** $(\tau_n,J_n)_{n\ge1}$ 是独立同分布的序列，每对具有第三十九章的时间-方向概率法；且整个时间序列与整个方向序列独立。

**证明。** 全局强解对停时有强 Markov 性。给定 $T_n$ 前的全部信息，移位过程 $X_{T_n+t}-X_{T_n}$ 的未来概率法只依赖于起点相位；该相位与原 $x_0$ 相同，因 $b$ 的周期性，下一完成时间与方向的条件联合概率法恰等于初始段，不依赖过去。递归得到各对独立同分布。再由定理39.2 的单对内部独立性，对任意有限个时间及方向的联合概率可分解成时间边缘乘积与方向边缘乘积；由生成整个序列概率法的柱事件，即得到两序列独立。证毕。

定义完成计数及有符号净绕行数
$$
 N_t=\max\{n\ge0:T_n\le t\},\qquad W_t=\sum_{i=1}^{N_t}J_i .
$$
（这里 $W_t$ 表示净绕行数，原随机微分方程中的 Brownian 运动在下文不再使用同一字母。）令
$\mathfrak m=\mathbb E\tau>0$、$s_\tau^2=\operatorname{Var}\tau$、$j=\mathbb E J$、$s_J^2=\operatorname{Var}J$。
由 (39.2)，这些量均有限；由 (39.7) 有 $|j|<1$、$s_J^2=1-j^2>0$。更新序列强大数定律给 $T_n/n\to\mathfrak m$ 几乎必然，因此 $T_n\to\infty$、每个固定 $t$ 的 $N_t$ 有限，并且
$$
 \frac{N_t}{t}\longrightarrow \frac1{\mathfrak m}\quad\text{几乎必然}.
 \tag{40.2}
$$
最后，在 $T_{N_t}\le t<T_{N_t+1}$ 内，未完成位移 $B_t=X_t-X_{T_{N_t}}$ 的绝对值严格小于 $L$，所以
$$
 X_t-x_0=L W_t+B_t,\qquad |B_t|<L.
 \tag{40.3}
$$
这给精确的实轴位移与整数绕行数之间的误差界。

## 40.2　平均速度的更新表达与圆周定常流一致

**定理40.2（从任一确定相位出发的平均速度）。**
$$
 \frac{X_t-x_0}{t}\longrightarrow v_{\rm ren}
          =\frac{Lj}{\mathfrak m}
          =\frac{DL(1-e^{-\mathcal A})}{Z}
          =LJ_{\mathrm s}\quad\text{几乎必然}.
 \tag{40.4}
$$

**证明。** 由方向序列强大数定律，当 $N_t\to\infty$，
$W_t/N_t\to j$ 几乎必然。结合 (40.2)–(40.3)，得到前两个等号和几乎必然收敛。再由 (39.7)，
$j=p_+-p_-=(1-e^{-\mathcal A})/(1+e^{-\mathcal A})$；由 (39.9)，$\mathfrak m=Z/[D(1+e^{-\mathcal A})]$，相除后给第三个等号。最后利用 (35.5) 的定常概率流式，得 $v_{\rm ren}=LJ_{\mathrm s}$。证毕。

式中没有假设初相位已服从定常密度。不同起始相位可能影响完成时间的部分高阶特征，但上述平均速度不依赖它。这与第37章从任意初始相位出发的修正坐标扩散极限相吻合。

## 40.3　利用更新时间和方向涨落求中心极限

将平均速度简记为 $v=Lj/\mathfrak m$，定义中心化单段奖励
$$
 Y_i=LJ_i-v\tau_i .
$$
命题40.1 给 $Y_i$ 独立同分布、均值零；由同一对中的独立性，
$$
 \sigma_Y^2=\operatorname{Var}Y_i
             =L^2 s_J^2+v^2 s_\tau^2>0 .
 \tag{40.5}
$$
若方向与持续时间并不独立，该方差本来还应含协方差项 $-2Lv\operatorname{Cov}(J,\tau)$；它在这里严格消失。

**定理40.3（更新奖励的扩散极限）。** 有
$$
 \frac{X_t-x_0-vt}{\sqrt t}\Longrightarrow
          \mathcal N\left(0,\frac{\sigma_Y^2}{\mathfrak m}\right).
 \tag{40.6}
$$
相应的有效扩散系数可表示为
$$
 D_{\rm eff}=\frac{L^2}{2\mathfrak m}\left[
        1-j^2+\frac{j^2s_\tau^2}{\mathfrak m^2}\right].
 \tag{40.7}
$$

**证明。** 首先令 $n(t)=\lfloor t/\mathfrak m\rfloor$。由 (40.2) 得 $|N_t-n(t)|/t\to0$ 依概率，且对具体随机指标 $N_t$ 不需要它与 $Y_i$ 独立。要比较两部分和，对任意 $\delta>0$，在 $|N_t-n(t)|\le\lfloor\delta t\rfloor+1$ 的事件上，它们差的绝对值至多固定中心 $n(t)$ 前后各 $\lfloor\delta t\rfloor+1$ 项的部分和最大绝对值。对 $t$ 足够大且 $\delta<1/(2\mathfrak m)$，向后索引有效；该反向排列仍是独立中心变量。利用 Kolmogorov 最大不等式，对任意 $\eta>0$，
$$
 \mathbb P\left(\left|\sum_{i=1}^{N_t}Y_i-
                       \sum_{i=1}^{n(t)}Y_i\right|>\eta\sqrt t\right)
 \le \mathbb P(|N_t-n(t)|>\lfloor\delta t\rfloor+1)
        +\frac{2(\lfloor\delta t\rfloor+1)\sigma_Y^2}{\eta^2 t}.
$$
先令 $t\to\infty$ 再令 $\delta\downarrow0$，得差除以 $\sqrt t$ 依概率趋零。确定指标的和由通常独立中心极限定理及 $n(t)/t\to1/\mathfrak m$，除以 $\sqrt t$ 趋于 $\mathcal N(0,\sigma_Y^2/\mathfrak m)$，故相同结论对随机指标成立。

其次，由 (40.3)
$$
 X_t-x_0-vt
   =\sum_{i=1}^{N_t}Y_i+B_t-v(t-T_{N_t}).
$$
$B_t$ 有界；且 $0\le t-T_{N_t}<\tau_{N_t+1}$。固定 $C>1/\mathfrak m$，由更新大数定律 $\mathbb P(N_t>Ct)\to0$。对任何 $\eta>0$，利用 (39.2) 指数尾界及并集界，
$$
 \mathbb P(\tau_{N_t+1}>\eta\sqrt t)
 \le\mathbb P(N_t>Ct)+(\lfloor Ct\rfloor+1)\mathbb P(\tau>\eta\sqrt t)
 \longrightarrow0 .
$$
故最后两项缩放后依概率趋零，由 Slutsky 定理得到 (40.6)。

关于有效扩散系数，第37章已经从周期 Poisson 修正子证明任意确定初相位的中心极限，其 Gaussian 方差为 $2D_{\rm eff}$，与第36章定常初相位下的方差率表达相同。两个中心极限适用于同一初始状态与同一速度，Gaussian 极限概率法唯一，故 $2D_{\rm eff}=\sigma_Y^2/\mathfrak m$；结合 (40.5)、$s_J^2=1-j^2$ 及 $v=Lj/\mathfrak m$，即为 (40.7)。这里援用已证明的有效方差率与中心极限的对应，不仅仅由弱分布极限就断言归一化二阶矩收敛。证毕。

特别当 $\mathcal A=0$ 时 $j=0$，有 $D_{\rm eff}=L^2/(2\mathfrak m)$，使用 (39.9) 便得 $D_{\rm eff}=DL^2/Z$。这与 (36.6) 的平衡特例相同（平衡时 $q_+(x)=e^{\Phi(x)}\int_0^Le^{-\Phi}$、$q_-(x)=e^{-\Phi(x)}\int_0^L e^\Phi$，代入可直接检查）。此时方向随机性已产生整个领先方差，而完成时间波动只影响更细的统计，不进入 (40.7) 的另一个贡献。非零漂移下，即使方向与完成时间独立，后者仍通过随机更新时钟改变有效扩散。

## 40.4　任意时间的完成绕行方向对称式

有限时间 $t$ 内的完成次数 $N_t$ 是整个时间序列的函数，因此依命题40.1 与方向序列独立。在条件 $N_t=n$ 下，$W_t$ 是 $n$ 个独立 $\pm1$ 变量之和。对整数 $m$，若 $n+m$ 为偶数且 $|m|\le n$，有
$$
 \mathbb P(W_t=m\mid N_t=n)
 =\binom n{(n+m)/2}p_+^{(n+m)/2}p_-^{(n-m)/2}.
$$
反号后的二项系数完全相同，两个权重交换，故比例为 $(p_+/p_-)^m=e^{\mathcal A m}$。不满足奇偶或范围时两概率皆零，所以可用乘法等式而非比值统一表达。

**定理40.4（有限时间完成绕行方向对称）。** 对任意 $t\ge0$ 和整数 $m$，
$$
 \mathbb P(W_t=m)=e^{\mathcal A m}\mathbb P(W_t=-m).
 \tag{40.8}
$$
所有实指数矩有限，并且
$$
 \mathbb E e^{kL W_t}
 =\mathbb E e^{(-\mathcal A/L-k)L W_t}\qquad(k\in\mathbb R).
 \tag{40.9}
$$

**证明。** 条件于 $N_t$ 时已经成立，乘上其概率法对 $n$ 求和即得 (40.8)。为确认实指数矩有限，对任意 $s>0$ 由 $\{N_t\ge n\}=\{T_n\le t\}$ 及 Markov 不等式，
$$
 \mathbb P(N_t\ge n)\le e^{st}(\mathbb Ee^{-s\tau})^n .
$$
因为 $\tau>0$ 几乎必然，$\mathbb Ee^{-s\tau}\to0$ 当 $s\to\infty$（支配收敛）。故对任给 $k$，选足够大的 $s$ 使 $e^{|k|L}\mathbb Ee^{-s\tau}<1$，由几何级数尾界得到 $\mathbb Ee^{|k|LN_t}<\infty$，再由 $|W_t|\le N_t$ 得所需有限性。对 (40.8) 乘 $e^{kLm}$ 后求和，再更换整数指标 $m\mapsto-m$，得到 (40.9)。证毕。

真实位移还含 $B_t$，所以不能把 (40.8) 当作连续位移在有限时间上的逐点密度比。由 (40.3) 对任意实 $k$，
$$
 e^{-|k|L}\mathbb E e^{kLW_t}
 \le\mathbb E e^{k(X_t-x_0)}\le e^{|k|L}\mathbb E e^{kLW_t}.
$$
设 $k^\star=-\mathcal A/L-k$，于是 (40.9) 给
$$
 \left|\log\mathbb E e^{k(X_t-x_0)}
       -\log\mathbb E e^{k^\star(X_t-x_0)}\right|
 \le L(|k|+|k^\star|).
 \tag{40.10}
$$
右侧与时间无关，故若某一实参数的单位时间对数指数矩极限存在，则其对称参数也有相同极限。这里给出了由完成绕行对称性产生的长时间指数增长对称条件，但未证明在所有实参数处极限存在、可微或对应全面的连续大偏差原则，这些各自需要另外的论证。

## 习题

<div data-mb-exercise="ch40-ex01">

**练习 40.1。** 由强 Markov 性及漂移周期性说明命题40.1 的独立同分布结论。为何若将每段的完成距离改为一个并非周期整数倍的长度，不能立即得到仍然同分布？

</div>

<div data-mb-exercise="ch40-ex02">

**练习 40.2。** 在 $b\equiv0$ 的 Brownian 模型，利用第39.3题的完成时间矩和 $p_+=p_-=1/2$，从 (40.4) 与 (40.7) 求 $v,D_{\rm eff}$ 。

</div>

<div data-mb-exercise="ch40-ex03">

**练习 40.3。** 若在某个周期模型中测得平均完成时间 $\mathfrak m=3$、其方差为 $2$，周期 $L=1$，正向完成概率 $3/4$，计算更新平均速度和有效扩散系数。只作代数计算，不假设这些参数必由指定漂移模型产生。

</div>

<div data-mb-exercise="ch40-ex04">

**练习 40.4。** 条件于 $N_t=4$，写出 $W_t=2$ 与 $W_t=-2$ 的概率并核对 (40.8) 的比值。若 $N_t=3$，说明上述两个事件为何都不可能。

</div>

<div data-mb-exercise="ch40-ex05">

**练习 40.5。** 用 $T_n$ 的 Laplace 变换证明固定 $t$ 时任意正实数 $\theta$ 均有 $\mathbb Ee^{\theta N_t}<\infty$，并解释 (40.8) 为何恰能推出 (40.9)。

</div>
