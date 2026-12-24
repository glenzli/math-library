# 第十八章　一片球形过密区何时掉头，以及线性理论如何给它记一个阈值

膨胀中的宇宙里，一团比平均稍密的尘埃起初也向外散开。自引力若足够强，这团物质可以先慢下来，再停住、向里落。第六章的线性增长率能描述开头，却不能拿来求最后的半径。本章先给球区半径算出完整的参数轨道，再把同一轨道的早期增长支延伸到理想塌缩时刻。这个有限的线性读数并不是真实的末态密度，它给下一章提供的是判断哪些初始涨落足以塌缩的一把尺子。

## 18.1 物理半径的有限质量方程

沿用第六章的质量密度记法。设背景为平直纯尘埃的 Einstein–de Sitter 模型，其宇宙时间 $t>0$，$a(t)\propto t^{2/3}$，背景质量密度为
$$
 \overline\mu(t)=\frac{1}{6\pi Gt^2}.
$$
取一个球对称、无压力、均匀过密的尘埃球区，跟踪包围固定质量 $M>0$ 的物质球壳，记其**物理**半径为 $R(t)$，在塌缩前假定壳层不相交。由牛顿壳层定理，外部球对称物质不对该壳产生净引力，所以
$$
 \ddot R=-\frac{GM}{R^2},\qquad
 \mathcal E=\tfrac12\dot R^2-\frac{GM}{R}.
 \tag{18.1}
$$
第二式是每单位壳质量的守恒能量；对时间求导并用第一式即可验证。均匀球的内部运动可取同一形状的缩放：内部半径系数缩成 $\xi$ 倍，包围质量缩成 $\xi^3$ 倍，各壳仍满足同一式子，因此保持均匀。这里选 $\mathcal E<0$ 的先展开后坍缩支，且把这支的起始时刻和背景共同放在 $t=0$。这是一种数学模型的匹配，不把牛顿近似外推到超视界时期或最后的尘埃奇点。

**定理 18.1（闭合尘埃球的摆线轨道）。** 令
$$
 A=\frac{GM}{2|\mathcal E|},\qquad
 B=\sqrt{\frac{A^3}{GM}}.
$$
所选支可写成
$$
 R=A(1-\cos\theta),\qquad
 t=B(\theta-\sin\theta),\qquad 0<\theta<2\pi.
 \tag{18.2}
$$
最大半径 $R_{\mathrm{ta}}=2A$ 发生于 $t_{\mathrm{ta}}=\pi B$；形式上的尘埃塌缩时刻是 $t_{\mathrm c}=2\pi B$。

**证明。** 在开区间内 $dt/d\theta=B(1-\cos\theta)>0$，所以 $\theta$ 可作时间参数。在 $R>0$ 的开支上，
$$
 \dot R=\frac{A}{B}\frac{\sin\theta}{1-\cos\theta},\qquad
 \tfrac12\dot R^2-\frac{GM}{R}=-\frac{GM}{2A}.
$$
后一式使用 $\sin^2\theta=(1-\cos\theta)(1+\cos\theta)$ 及 $A^3/B^2=GM$。除最大半径点，导出守恒式的运动方程成立；在该点用光滑延拓，同一方程仍成立。$\dot R$ 在 $\theta=\pi$ 前为正、之后为负，代入 (18.2) 分别得到停胀和塌缩时刻。这条由壳引力得到的动力学与 [Gunn 与 Gott 的球对称坠入模型](https://adsabs.harvard.edu/pdf/1972ApJ...176....1G)同脉络，此处只保留均匀无压球部分。

## 18.2 真实密度比和线性阈值分别怎么来

均匀球的平均质量密度为 $\mu_{\mathrm s}=3M/(4\pi R^3)$，定义非线性相对偏差 $\delta_{\mathrm{NL}}=\mu_{\mathrm s}/\overline\mu-1$。

**命题 18.2（两种密度读数）。** 在 (18.2) 的轨道上，
$$
 \begin{aligned}
 1+\delta_{\mathrm{NL}}(\theta)
  &=\frac{9}{2}\frac{(\theta-\sin\theta)^2}{(1-\cos\theta)^3},\\
 \delta_{\mathrm L}(\theta)
  &=\frac35\left[\frac34(\theta-\sin\theta)\right]^{2/3},
 \end{aligned}
 \tag{18.3}
$$
其中 $\delta_{\mathrm L}$ 是与早期真偏差匹配的线性增长支。它在形式塌缩时刻的读数为
$$
 \delta_{\mathrm c}
    =\frac35\left(\frac{3\pi}{2}\right)^{2/3}\approx1.686.
 \tag{18.4}
$$

**证明。** 用两份密度及 $GM B^2=A^3$，直接得到 (18.3) 第一式。对 $\theta\downarrow0$，用
$$
 \theta-\sin\theta=\frac{\theta^3}{6}
             \left(1-\frac{\theta^2}{20}+O(\theta^4)\right),\qquad
 1-\cos\theta=\frac{\theta^2}{2}
             \left(1-\frac{\theta^2}{12}+O(\theta^4)\right)
$$
得 $\delta_{\mathrm{NL}}=(3/20)\theta^2+O(\theta^4)$。时间满足 $t\sim B\theta^3/6$，所以这一增长与 $t^{2/3}$ 同阶，且不含第六章的衰减支 $t^{-1}$。将线性解写成 $C t^{2/3}$，以早期系数 $3/20$ 定出 $C$，代入 (18.2) 就是 (18.3) 第二式。最后取 $\theta\uparrow2\pi$，第二式有限且给出 (18.4)，而第一式中 $1-\cos\theta\to0$，真实密度比发散。

在最大半径处，$1+\delta_{\mathrm{NL}}=9\pi^2/16\approx5.55$，已不能称作小扰动；同一时刻的 $\delta_{\mathrm L}=(3/5)(3\pi/4)^{2/3}\approx1.062$。两个读数的意义从此分开。$\delta_{\mathrm c}$ 是把早期小扰动按线性方程推到塌缩日所得到的数，不是团块最后的实际密度对比。

## 18.3 为什么模型还常给出另一种数值

无压球的精确式不会自动给出塌缩后的稳定半径。额外假设有一个近似均匀、质量仍为 $M$ 的稳定终态，停胀后到终态可用能量守恒，且可把稳定态放在背景的 $t_{\mathrm c}$。再假设该终态满足球形系统的维里关系 $2K+U=0$，则才有下列估计。

**推论 18.3（附加维里假设下的密度比）。** 在这些额外假设下，稳定半径 $R_{\mathrm v}=R_{\mathrm{ta}}/2$，而稳定球平均密度与 $t_{\mathrm c}$ 背景密度之比为 $18\pi^2$。

**证明。** 均匀自引力球的势能 $U(R)=-3GM^2/(5R)$ 可用逐层组装公式 $-G\int_0^R M(r)\,dM(r)/r$ 算出，其中 $M(r)=M(r/R)^3$。停胀时动能均为零，终态总能量则由维里关系为 $U(R_{\mathrm v})/2$。两能量相等，给出 $R_{\mathrm v}=R_{\mathrm{ta}}/2$。球的平均密度因此比停胀时大 $8$ 倍；背景密度随 $t^{-2}$ 降低，而 $t_{\mathrm c}=2t_{\mathrm{ta}}$，故终态密度比是 $8\cdot4\cdot(9\pi^2/16)=18\pi^2$。

这个数是带上维里假设的**密度比**，若写相对偏差则还要减一。它与 (18.4) 的线性阈值不是同一种数，也不适合原样套用到有真空能、非球形和壳交叉的模型。

## 18.4 习题

<div data-mb-exercise="ch18-ex01">

**18.1** 从 (18.2) 直接求 $\dot R$ 和 $\ddot R$，在 $\theta=\pi$ 处也核对加速度。证明最大半径并不是静力平衡。

</div>

<div data-mb-exercise="ch18-ex02">

**18.2** 分别用 (18.3) 算在 $t_{\mathrm{ta}}$ 的密度比 $1+\delta_{\mathrm{NL}}$ 与 $\delta_{\mathrm L}$，再求 $\delta_{\mathrm L}(t_{\mathrm c})/\delta_{\mathrm L}(t_{\mathrm{ta}})$。

</div>

<div data-mb-exercise="ch18-ex03">

**18.3** 把 (18.3) 继续展开到 $\theta^4$ 项，证明在 $\delta_{\mathrm L}\downarrow0$ 时
$$
 \delta_{\mathrm{NL}}
       =\delta_{\mathrm L}+\frac{17}{21}\delta_{\mathrm L}^2
                         +O(\delta_{\mathrm L}^3).
$$

</div>

<div data-mb-exercise="ch18-ex04">

**18.4** 保留正文的额外维里假设，但先拿终态球的密度与停胀时刻背景比较，然后与塌缩时刻背景比较。分别求密度比，解释为什么换参照时刻也会改变结果。

</div>

<div data-mb-exercise="ch18-ex05">

**18.5** 固定包围质量 $M$，将负能量改为 $4\mathcal E$，其共同时间原点仍为零。求最大半径和塌缩时刻分别变为原来的多少倍，并说明线性塌缩阈值是否随之改变。

</div>

[查看习题解答](SOLUTIONS.md#第十八章)
