# 第四十三章　复频率裂得很快，扬声器和接收器就一定看得更清楚吗

上一章的例外点有一个看似惊人的性质：小到很难测的失谐，却能使两个复频率按平方根分开。问题是，拿一个固定频率驱动某只腔，并在另一只腔记录振幅，仪器读到的并不是这两个复数的差。它读到的是两个模态共同留下的响应，甚至某个驱动方向会完全看不到二重极点。本章精确区分复平面极点的位置、实频率的幅相曲线和一个具体现实误差模型下的统计精度。

## 43.1　同一块算子，两个端口可能看见不同阶的极点

沿用 (42.1)，现在要求严格正的最小损耗 $\gamma_*=\Gamma-|g|>0$。取固定的输入列向量 $f$、读出列向量 $w$，在实角频率 $\omega$ 上施加谐波外力：
$$
 i\dot u=Mu+f e^{-i\omega t}.
$$
自由项衰减后，周期解振幅为 $(\omega I-M)^{-1}f$，读数为 $H(\omega)=w^*(\omega I-M)^{-1}f$。延拓到复频率时，以 $z=\omega-\lambda_0=\omega-\Omega+i\Gamma$，(42.2) 给
$$
 R(\omega)=(\omega I-M)^{-1}=\frac{zI+K}{z^2-D},\qquad
 H(\omega)=\frac{z\,w^*f+w^*Kf}{z^2-D}.
 \tag{43.1}
$$
证明只需 $(zI-K)(zI+K)=(z^2-D)I$。在例外点 $D=0$，若 $w^*Kf\ne0$，$H$ 在复频率 $\lambda_0$ 有二重极点；若 $w^*Kf=0$ 但 $w^*f\ne0$，只见一重极点；两者都为零时这一输出恒零。矩阵有 Jordan 块不代表每个端口都观测到同一个极点阶数。

**例 43.1（输入第一腔、读第二腔）。** 取 $f=e_1,w=e_2$。则 $w^*f=0,\ w^*Kf=\kappa$。在 $g>0,\kappa=g,\delta=0$ 的例外点，
$$
 H_{21}(\omega)=\frac{\kappa}{(\omega-\Omega+i\Gamma)^2},\qquad
 |H_{21}(\omega)|^2
   =\frac{\kappa^2}{[(\omega-\Omega)^2+\Gamma^2]^2}.
 \tag{43.2}
$$
在实轴只有一个峰，强度半峰全宽为 $2\Gamma\sqrt{\sqrt2-1}$。求宽度时要先让强度降为一半再开平方，不能把一重极点的 $2\Gamma$ 沿用到这里。若只改变输入为 $K$ 的零本征方向，二重极点的系数就消失；这不改变内部矩阵的本征值。

## 43.2　实频上的失谐导数为什么有上界

设 $\delta$ 改变时保持损耗与耦合不变，$J=\operatorname{diag}(1,-1)=\partial_\delta M$。在真实频率上可以对整个解算子微分，而不必对两个已合并的本征频率分别微分。

**定理 43.2（被动实轴的统一响应界）。** 对任意实 $\omega$，
$$
 \|R(\omega)\|\le\frac1{\gamma_*},\qquad
 \partial_\delta R=RJR,\qquad
 |\partial_\delta H(\omega)|\le
                \frac{\|w\|\|f\|}{\gamma_*^2}.
 \tag{43.3}
$$
**证明。** 记 $B=\omega I-M$。$M$ 的实 Hermite 部分只对 $\langle v,Bv\rangle$ 贡献实数，虚部为
$$
 \operatorname{Im}\langle v,Bv\rangle
   =(\Gamma+g)|v_1|^2+(\Gamma-g)|v_2|^2
   \ge\gamma_*\|v\|^2 .
$$
因此 $\|Bv\|\|v\|\ge|\langle v,Bv\rangle|\ge\gamma_*\|v\|^2$，有限维中 $B$ 必可逆且逆范数受控。微分 $BR=I$ 得 $\partial_\delta R=RJR$，用 $\|J\|=1$ 再乘两个端口向量即得最后一式。这个界没有用谱的可对角化，因而在例外点也成立。$\square$

进一步，两个不同失谐的预解式满足 $R_{\delta_2}-R_{\delta_1}=(\delta_2-\delta_1)R_{\delta_2}JR_{\delta_1}$。所以固定整个器件和两个端口，在实频率上由小失谐产生的读数变化至多是一阶大小，而非一定有平方根级跳变。若同时缩小最小损耗，界常数也会改变；这不是关于无损或有增益系统的界。

在例 43.1 的耦合固定为 $\kappa=g$ 时，小实失谐把 $D$ 变成 $\delta^2-2ig\delta$。于是
$$
 \left.\frac{\partial H_{21}}{\partial\delta}\right|_{\delta=0}
     =-\frac{2ig\kappa}{(\omega-\Omega+i\Gamma)^4}.
 \tag{43.4}
$$
在 $\omega=\Omega$，$H_{21}$ 的基线为实数，导数却是纯虚数。复幅度的一个正交分量会有一阶反应，单独测强度则在 $\delta=0$ 没有一阶信号。选什么读数不是一个可以略掉的细节。

## 43.3　端口读出和噪声同时指定后，才有统计信息

为区分数学概念，设一次观察 $Y=H(\omega)+\varepsilon$，其中 $\varepsilon$ 是圆对称复高斯误差，$\mathbb E|\varepsilon|^2=\sigma^2$，实部和虚部各占一半方差，并且 $\sigma^2$ 不随 $\delta$ 改变。对实参数 $\delta$，
$$
 \mathcal I(\delta)=\frac{2|\partial_\delta H(\omega)|^2}{\sigma^2}
           \le \frac{2\|w\|^2\|f\|^2}{\sigma^2\gamma_*^4}.
 \tag{43.5}
$$
推导：对密度 $e^{-|Y-H|^2/\sigma^2}/(\pi\sigma^2)$ 取对数微分，得 $2\operatorname{Re}(\bar\varepsilon\,\partial_\delta H)/\sigma^2$；圆对称性给其方差为 (43.5)。因此在这个固定端口、固定噪声方差的实验里，平方根的本征值裂分并不造出发散的信息。比较不同设备、噪声或耗散预算，仍须先说明这些量如何配平；[Langbein](https://doi.org/10.1103/PhysRevA.98.023805) 在更一般的测量讨论中也区分了谱分裂和读出精度。

类似的结论可在时域核对。若 $U_\delta(t)=e^{-iM(\delta)t}$，对时间演化方程作失谐导数，得到
$$
 \partial_\delta U_\delta(t)
  =-i\int_0^t U_\delta(t-s)J U_\delta(s)\,ds,\qquad
 \|\partial_\delta U_\delta(t)\|\le t e^{-\gamma_*t}.
 \tag{43.6}
$$
第一式由非齐次的一阶矩阵初值问题给出，第二式对两段演化分别使用 (42.4)。在给定观察时长，矩阵指数的响应同样平滑地跨过例外点。真实曲线可以表现出二重极点和 $t$ 型衰减，然而读数的变化仍由完整的驱动、演化和观测所决定，不是只有谱根之间的差。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1　怎样让二重极点在端口里消失。** 在 $g>0,\kappa=g,\delta=0$ 时求 $\ker K$ 的非零向量 $v$。以其单位归一化作为输入 $f$，分别选 $w=f$ 与 $w\perp f$，计算 (43.1) 的读出。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2　半高宽与因果冲激。** 从 (43.2) 重算强度半峰全宽。再设外力为 $f\delta_0(t)$、起始时在静止，$f=e_1$，求 $t>0$ 第二腔的振幅；注意冲激跳跃条件里的 $i$。

</div>

<div data-mb-exercise="ch43-ex03">

**43.3　复读数和强度读数的局部区别。** 在例 43.1 固定 $\omega=\Omega,\kappa=g$，求 $|H_{21}|^2$ 对 $\delta$ 的首个非零更正。单看强度能否区分 $\delta$ 的正负？如果改测复幅度，哪一个分量先变？

</div>

<div data-mb-exercise="ch43-ex04">

**43.4　固定复高斯误差时的例外点信息。** 用 (43.4) 和 (43.5) 求 $\omega=\Omega,\delta=0$ 的精确 Fisher 信息。说明这个数为什么虽可随共同改变的损耗变大，却没有在固定器件上随 $\delta\to0$ 发散。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5　增加观察时间能让瞬态导数无界吗？** 用 (43.6) 求其右端在 $t\ge0$ 的最大值，并说明 $\gamma_*>0$ 为什么是这条结论不可省略的假设。区分「这个上界在零损耗时失效」与「任意给定零损耗系统的某个端口一定发散」。

</div>

[查看习题解答](SOLUTIONS.md#第四十三章)
