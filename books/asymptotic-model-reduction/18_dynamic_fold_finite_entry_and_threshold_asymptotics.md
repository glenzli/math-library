# 第十八章　有限时间出发，与在固定阈值离开，分别改动多少延迟

[第九章](09_dynamic_fold_riccati_delay.md)已经证明，扫过静态折叠后，二次原型会再走 $\varepsilon^{2/3}$ 量级的时间。本章不重做这个尺度判定，而问两个不同的误差：从有限的过去出发，和用某个可观测阈值来报告离开，哪一个对延迟的改动更大？用 Airy 的两个基本解分离初值贡献，再用极点附近的 Taylor 展开读出阈值修正。

## 18.1 用两条线性解记录初值

仍用第九章的原型
$$
\varepsilon x'(t)=-t-x(t)^2,\qquad
s=t/\varepsilon^{2/3},\qquad X=x/\varepsilon^{1/3}.
$$
因此 $X'=-s-X^2$，这里 $X'$ 对 $s$ 求导。写 $A(z)=\operatorname{Ai}(z)$，采用《特殊函数》第二十章的归一化；同一 Airy 解与动态折叠的关系可参看 [Li、Ye、Qian 与 Huang 的标量模型](https://doi.org/10.1016/j.physd.2019.02.005)。所用背景为 $A''(z)=zA(z)$，$A(z)>0$ 对 $z\ge0$，以及在正无穷处
$$
 A(z)\sim\frac{z^{-1/4}}{2\sqrt\pi}e^{-2z^{3/2}/3},
 \qquad A'(z)/A(z)=-\sqrt z-\frac{1}{4z}+O(z^{-5/2}).
$$
由这些性质，$-A'(-s)/A(-s)$ 是第九章唯一从远过去选中的 $X_*(s)$；其首个极点记为 $s_*>0$，正是 $A(-s_*)=0$ 的第一处正 $s$ 值。

在 $z\ge1$ 取第二解 $B(z)=A(z)\int_1^z A(u)^{-2}du$，并用线性初值问题将其延到实轴。积分公式只在所述正区间使用，不能越过 $A$ 的零点去套。求导给 Wronskian $AB'-A'B=1$。由 $A(u)^{-2}\sim4\pi u^{1/2}e^{4u^{3/2}/3}$ 和指数的导数，积分与 $e^{4z^{3/2}/3}$ 的比趋于 $2\pi$。进一步得到
$$
 B(z)\sim\sqrt\pi\,z^{-1/4}e^{2z^{3/2}/3},\qquad
 \frac{B'(z)}{B(z)}
 =\frac{A'(z)}{A(z)}
   +\frac{A(z)^{-2}}{\int_1^z A(u)^{-2}du}\sim\sqrt z .
$$

**命题 18.1（有限进入造成的极点偏差）。** 固定 $a>0$ 与 $0<c_1\le c_2<\infty$，从 $t=-a$ 以 $c_1\sqrt a\le x(-a)\le c_2\sqrt a$ 出发。令 $R=a/\varepsilon^{2/3}$、$X_0=x(-a)/\varepsilon^{1/3}$。对充分小的 $\varepsilon$，解的线性分子可以选为 $u_\lambda(s)=A(-s)+\lambda B(-s)$，其中
$$
\lambda=-\frac{A'(R)+X_0 A(R)}{B'(R)+X_0 B(R)},\qquad
|\lambda|=O(e^{-4R^{3/2}/3}).
$$
解为 $X=u_\lambda'/u_\lambda$，其首次极点在
$$
s_\lambda=s_*-\frac{\lambda}{A'(-s_*)^2}+O(\lambda^2).
$$
这些估计对给定的初值带一致。

**证明。** $u''+s u=0$ 的任意非零解在不为零处的比值 $u'/u$ 解 Riccati 方程。把初值代入上式，注意 $u_\lambda'$ 对 $s$ 而 $A',B'$ 对自身自变量，给系数公式。因 $X_0$ 落在固定倍数的 $\sqrt R$ 之间，分母 $B(R)\,[B'(R)/B(R)+X_0]$ 为正且为 $\sqrt R\,B(R)$ 的量级；分子上界为常数乘 $\sqrt R\,A(R)$。由两函数在正端的增长/衰减比，得到指数估计。

还需排除混入 $B$ 后在早处出现新极点。在 $z=R$，Wronskian 给 $A(R)+\lambda B(R)=1/[B'(R)+X_0 B(R)]>0$。而 $B/A$ 在 $[1,R]$ 上单调从零增大；若 $\lambda\ge0$ 则 $1+\lambda B/A$ 始终正，若 $\lambda<0$ 则它在 $R$ 的值最小、仍正。故 $s\in[-R,-1]$ 没有零点。在固定紧区间 $[-1,s_*-\eta]$ 内，$A(-s)$ 有正下界，小系数 $\lambda$ 不会造出零点。剩下 $s_*$ 的小邻域由简单零点与隐函数定理给唯一的零点 $s_\lambda$；在零点对参数求导，得
$$
\frac{ds_\lambda}{d\lambda}\bigg|_{\lambda=0}
=\frac{B(-s_*)}{A'(-s_*)}
=-\frac1{A'(-s_*)^2},
$$
最后一步用 Wronskian 在 $A(-s_*)=0$ 处的值。在线性解之前没有零点的区间，Riccati 初值唯一性保证这就是原轨迹。

## 18.2 不等到发散，固定阈值会早多久

**定理 18.2（固定阈值的首个有限读数）。** 在命题 18.1 的起点条件下，固定 $D>0$，记首次到达 $x=-D$ 的时间为 $t_D$。当 $\varepsilon\downarrow0$，
$$
t_D
=\varepsilon^{2/3}s_*-\frac{\varepsilon}{D}
+O\!\left(\frac{\varepsilon^{5/3}}{D^3}
    +\varepsilon^{2/3}e^{-4a^{3/2}/(3\varepsilon)}\right).
$$

**证明。** 在 $t<0$，零值处 $x'=-t/\varepsilon>0$，从正初值不能首次自上穿零；到 $s>0$ 后 $X'=-s-X^2<0$，且向第一个极点趋负无穷（其比值的单极部为 $1/(s-s_\lambda)$）。故阈值只被穿一次。对任意固定早于 $s_*$ 的正时刻，$\lambda$ 小时 $X$ 有统一界，而 $D/\varepsilon^{1/3}\to\infty$，所以阈值时刻靠近 $s_\lambda$。

令 $\zeta=s-s_\lambda$，$u_\lambda(s_\lambda)=0$、$u_\lambda'(s_\lambda)\ne0$，且 $u_\lambda''(s_\lambda)=-s_\lambda u_\lambda(s_\lambda)=0$。对方程再微分知三阶导数为 $-s_\lambda u_\lambda'(s_\lambda)$。在小邻域作 Taylor 展开、提取一阶零因子后，
$$
\frac{u_\lambda'}{u_\lambda}
=\frac1\zeta-\frac{s_\lambda}{3}\zeta+O(\zeta^2).
$$
小 $\lambda$ 下各导数有统一界，且一阶导数远离零，故这个余项一致。令 $\delta=s_\lambda-s_D$（$s_D=t_D/\varepsilon^{2/3}$），$H=D/\varepsilon^{1/3}$，即 $H=1/\delta+O(\delta)$。先得 $\delta$ 与 $H^{-1}$ 同阶，再将两边乘 $\delta$ 给 $\delta=H^{-1}+O(H^{-3})$。乘回时间尺度，并用 $R^{3/2}=a^{3/2}/\varepsilon$ 代入命题 18.1，得所列展开。

这两个修正的量级不同。固定时刻进入的初值带只留指数小的差别，选用有限阈值则系统性地提前 $\varepsilon/D$。前一项不能拿来解释后一项；若希望在有误差的观测里继续读出阈值修正，必须先比较模型误差能否小到同一阶。

## 习题

<div data-mb-exercise="ch18-ex01">

**练习 18.1。** 若在 $s=-R$ 精确从远过去所选解 $X_*(-R)$ 出发，算出 $\lambda$，并解释为什么早期进入时刻改变不会在这个特殊初值下改动任何后续轨迹。

</div>

<div data-mb-exercise="ch18-ex02">

**练习 18.2。** 若从冻结平衡进入，即 $X_0=\sqrt R$，用正文的 Airy 渐近式算 $\lambda$ 的带常数首项。它使极点略早还是略晚？

</div>

<div data-mb-exercise="ch18-ex03">

**练习 18.3。** 对同一条轨迹取 $0<D_1<D_2$，求两个阈值时刻之差的首项。为什么初值混入导致的极点误差不会留在这条差值里？

</div>

<div data-mb-exercise="ch18-ex04">

**练习 18.4。** 固定一个充分大的 $R$，在命题的初值带内将 $X_0$ 稍增。用系数公式和零点处 Wronskian 判断新极点向哪边移，不要只依赖渐近不等式方向。

</div>

<div data-mb-exercise="ch18-ex05">

**练习 18.5。** 把模型改为 $\varepsilon x'=-\beta t-\alpha x^2$，其中 $\alpha,\beta>0$，仍从固定过去时刻以正平衡的量级出发。求归一至同一 Riccati 方程的时间、振幅尺度，并给固定阈值 $-D$ 的首项延迟与第一项提前修正。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
