# 第二十二章　限制整条路径的最高振幅，为什么常数变了

平方积分允许某一小段波动大一些，只要别处补得够安静。最高振幅不允许这种交换：一个时间点越界，整条路径就失败。这使上一章的协方差谱不再是最便利的工具。本章改为跟踪在窄区间中尚未碰墙的布朗路径，从吸收热核读条件概率。运动可以在窗口内任意位置结束，桥却还要回到指定端点，所以它们虽共用一个指数，前面的系数仍不同。

## 22.1 碰墙就退出：这是吸收边界

设 $W$ 的生成算子为 $\tfrac12\partial_x^2$，初态为 $x\in(-\varepsilon,\varepsilon)$。记 $\tau_\varepsilon=\inf\{t\ge0:|W_t|\ge\varepsilon\}$。

**引理 22.1（区间内被杀死的转移核）。** 对 $t>0$、$x,y\in(-\varepsilon,\varepsilon)$，有
$$
 P_x(W_t\in dy,\ \tau_\varepsilon>t)=K_t^\varepsilon(x,y)\,dy,
$$
其中
$$
 K_t^\varepsilon(x,y)=\frac1\varepsilon
     \sum_{j=1}^{\infty}
        e^{-j^2\pi^2t/(8\varepsilon^2)}
        \sin\frac{j\pi(x+\varepsilon)}{2\varepsilon}
        \sin\frac{j\pi(y+\varepsilon)}{2\varepsilon}.
 \tag{22.1}
$$

**证明。** 要在两个端点都取零，标准正交本征函数是 $\varepsilon^{-1/2}\sin(j\pi(x+\varepsilon)/(2\varepsilon))$，对应 $-\tfrac12\partial_x^2$ 的特征值为 $j^2\pi^2/(8\varepsilon^2)$。对任意紧支撑在区间内的光滑 $f$，将右侧核与 $f$ 积分得 $u(t,x)$。傅里叶正弦系数快速衰减（由分部积分），所以 $u_t=\tfrac12 u_{xx}$，边界值为零，初值为 $f$，且在固定有限时间内这些微分可逐项处理。对 $u(t-s,W_s)$ 在 $s=t\wedge\tau_\varepsilon$ 前用 Itô 公式：漂移恰消失，随机积分有有界的被积函数。在碰墙的路径上终值为零，未碰墙时终值为 $f(W_t)$，故 $u(t,x)=E_x[1_{\{\tau_\varepsilon>t\}}f(W_t)]$。光滑紧支撑测试函数刻画区间内的有限测度，证明密度式。它不是反射核：反射会把越界者继续留在区间，导致积分质量恒为一。

## 22.2 运动对终点积分，桥把终点钉住

取标准运动 $W_0=0$ 与桥 $G_t=W_t-tW_1$。仍用上一章的区间 $[0,1]$，记 $p_1(0,y)=(2\pi)^{-1/2}e^{-y^2/2}$。

**定理 22.2（一致范数小球的精确和式）。** 对任意 $\varepsilon>0$，
$$
 \begin{split}
 P(\|W\|_\infty<\varepsilon)
 &=\frac4\pi\sum_{k=0}^{\infty}
      \frac{(-1)^k}{2k+1}e^{-(2k+1)^2\pi^2/(8\varepsilon^2)},\\
 P(\|G\|_\infty<\varepsilon)
 &=\frac{\sqrt{2\pi}}\varepsilon
      \sum_{k=0}^{\infty}e^{-(2k+1)^2\pi^2/(8\varepsilon^2)}.
 \end{split}
 \tag{22.2}
$$

**证明。** 运动小球是事件 $\tau_\varepsilon>1$，故将（22.1）中的 $t=1,x=0$ 对 $y$ 积分。偶数项在 $x=0$ 为零，奇数项中 $\sin(j\pi/2)=(-1)^{(j-1)/2}$，再乘上正弦的积分 $4\varepsilon/(j\pi)$，得首式。

对桥，需要取更窄的终点窗口来解释条件，而不是把概率为零的 $W_1=0$ 直接拿来相除。事实上对任意 $|y|<\varepsilon$，有
$$
 P\!\left(\sup_{0\le t\le1}|G_t+t y|<\varepsilon\right)
      =K_1^\varepsilon(0,y)/p_1(0,y).
 \tag{22.3}
$$
由[第十二章](12_brownian_bridge_spectrum_and_norm.md)，整条 $G$ 和 $W_1$ 独立，所以（22.3）左侧给定 $W_1$ 落在任意窗口仍不变。若窗口为 $|W_1-y|<\eta$，则 $\|W-(G+t y)\|_\infty<\eta$。对任意 $\delta\in(0,\varepsilon-|y|)$，令 $\eta<\delta$，便可用运动在半宽 $\varepsilon-\delta$、$\varepsilon+\delta$ 内未越界的同窗口条件概率夹住左侧。先令 $\eta\downarrow0$，这两个条件概率由（22.1）和自由终点密度的连续性分别趋于 $K_1^{\varepsilon-\delta}(0,y)/p_1(0,y)$ 与 $K_1^{\varepsilon+\delta}(0,y)/p_1(0,y)$。再令 $\delta\downarrow0$，核级数在半宽的正邻域内一致收敛并连续，便得（22.3）。取 $y=0$，两正弦因子相同，奇数时平方为一，代入 $p_1(0,0)$ 得第二式。两式右侧在 $\varepsilon>0$ 连续，所以用不严格的 $\le$ 也不改变它们。

## 22.3 指数相同，乘在前面的却不一样

**推论 22.3（确定的首项与比较）。** 当 $\varepsilon\downarrow0$，
$$
 \begin{split}
 P(\|W\|_\infty\le\varepsilon)
    &\sim \frac4\pi e^{-\pi^2/(8\varepsilon^2)},\\
 P(\|G\|_\infty\le\varepsilon)
    &\sim \frac{\sqrt{2\pi}}\varepsilon e^{-\pi^2/(8\varepsilon^2)}.
 \end{split}
 \tag{22.4}
$$
容许上界相同的情况下，给布朗运动限制最高振幅比限制平方平均振幅的概率指数还要小，大小之比的 $\varepsilon^2$ 对数极限是 $-(\pi^2-1)/8$。

**证明。** 两个和式都由 $k=0$ 的项支配；把首项提出后，$k\ge1$ 的差至少为次级指数 $e^{-\pi^2/\varepsilon^2}$，余下和也可由几何级数一致做小。对两种路径各取 $\varepsilon^2$ 乘对数，得到同一个 $-\pi^2/8$。再减去[上一章](21_brownian_l2_small_ball_and_laplace_steepening.md)的 $-1/8$，得到指定比较；对桥同样可按对数首项比较。概率次序也与逐路径 $\|V\|_2\le\|V\|_\infty$ 相符，但只靠这个逐路径不等式本身算不出差的常数。

**例题 22.4（两种条件的大小也不能混用）。** 在相同长度、半宽很小时，桥的最高振幅小球概率约为运动概率的 $(\pi\sqrt{2\pi}/4)\varepsilon^{-1}$ 倍。运动需要在窗内结束、桥已经被条件成了零终点。这个比例是两个概率首项的比值，不是说把一个同分布运动样本的末端强行平移后，路径一定更靠近零。

## 22.4 小结：不同范数对应不同的谱问题

平方能量用的是整个高斯协方差的振型；最高振幅用的是布朗运动在空间窗口内不被杀死的热核。两者都能写成正弦的谱式，却对不同对象用边界条件。最高振幅的首项只需要最低的吸收特征值，前置系数还要看是保留任意终点还是钉住某一点。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1。** 把吸收窗口换成 $(0,L)$，初点为 $x=\alpha L$、$0<\alpha<1$。求 1 单位时间未碰墙的谱和，并给 $L\downarrow0$ 时的首项。

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2。** 对零终点的标准桥，将窗口改成 $(-a\varepsilon,b\varepsilon)$，固定 $a,b>0$。给其非退出概率的精确核表达、对数系数和乘性首项。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3。** 对桥和运动分别比较以 $\varepsilon$ 为半径的一致范数小球与 $L^2$ 小球的概率比，给 $\varepsilon^2$ 乘其对数的极限。用逐路径的不等式核对符号。

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4。** 令布朗桥从零通向 $y=\alpha\varepsilon$、$|\alpha|<1$，即以 $G_t+\alpha\varepsilon t$ 表示。求还留在 $(-\varepsilon,\varepsilon)$ 的概率首项。若 $|\alpha|\ge1$，严格不越界的概率又是多少？

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5。** 给定标准运动在 $[0,1]$ 内未离开 $(-\varepsilon,\varepsilon)$，求 $W_1/\varepsilon$ 随 $\varepsilon\downarrow0$ 的极限密度，并与区间上的均匀分布比较。

</div>
