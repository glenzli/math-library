# 第三十八章　Hamilton 扰动的一阶平均怎样在保持正则结构的条件下进行

上一章解决了环面上的沿流求导方程，并指出小除数的困难。现在把它用于作用量–角坐标下的有限 Fourier 扰动：我们想消去 Hamilton 函数中快速振荡的角变量依赖，却不能随意替换变量，因为还要保持正则结构。用一个辅助 Hamilton 函数生成短时间辛变换，即可精确给出一阶平均与有限时间的动作量误差界；若存在真正的共振，则相应角依赖必须留在一阶模型中。本章只处理这一有限阶正规化，不声称已解决无限阶 KAM 不变环面的存在性。

## 38.1 一个有限 Fourier Hamilton 扰动

取开集 $\mathcal U\subset\mathbb R^d$，标准作用量–角变量
$(\theta,I)\in\mathbb T^d\times\mathcal U$。约定
$$
 \{F,G\}=\partial_\theta F\cdot\partial_I G
                -\partial_I F\cdot\partial_\theta G,
 \quad \dot\theta=\partial_I H,\quad \dot I=-\partial_\theta H.
$$
考虑
$$
 H_\varepsilon(\theta,I)=H_0(I)+\varepsilon F(\theta,I),\qquad
 F=\sum_{k\in\mathcal K} F_k(I)e^{ik\cdot\theta},
 \tag{38.1}
$$
其中有限指标集合 $\mathcal K\subset\mathbb Z^d$ 对负号对称、含零（某些系数可以为零），$F$ 实值且 $H_0,F_k$ 足够光滑（下文取 $C^\infty$）。记 $\omega(I)=\partial_I H_0(I)$。为避免含混地宣称对一个开放区域里的所有无穷多模态均有 Diophantine 下界，本章在给定紧作用量区域附近只要求有限模式的除数有下界。

设 $\mathcal U_0$ 为有紧闭包的开作用量区域，$\overline{\mathcal U_0}\subset\mathcal U$。若存在 $\gamma>0$，使
$$
 |k\cdot\omega(I)|\ge\gamma \quad
 \text{对所有 }k\in\mathcal K\setminus\{0\},\
 I\text{ 在 }\overline{\mathcal U_0}\text{ 的某开邻域中},
 \tag{38.2}
$$
则上一章有限 Fourier 方程给
$$
 S(\theta,I)=\sum_{k\in\mathcal K\setminus\{0\}}
           \frac{F_k(I)}{i k\cdot\omega(I)}e^{ik\cdot\theta},\qquad
 D_{\omega(I)} S=F-F_0 .
 \tag{38.3}
$$
该 $S$ 在所述邻域光滑且为实值，因为 $F_{-k}=\bar F_k$ 和除数的共轭关系。有限模式共振条件 (38.2) 给了关于动作量求导时可使用的分母下界；若仅在一个点的频率非共振，不自动保证在某个区域所有无穷模态都非共振。

## 38.2 由辅助 Hamilton 流生成正则变换

记 $\Phi_S^\varepsilon$ 为辅助 Hamilton 函数 $S$ 的时间 $\varepsilon$ 流映射。对任意固定的紧集 $\mathcal V\subset\mathcal U_0$，标准光滑 ODE 的局部存在性和紧性给出一个统一的小 $\varepsilon_0>0$，使从 $\mathbb T^d\times\mathcal V$ 出发的辅助流在 $|\varepsilon|\le\varepsilon_0$ 时存在并留在定义 $S$ 的邻域。Hamilton 流保持辛形式，故该映射为正则变换（局部以逆时间流为逆）。

**定理 38.1（一阶非共振正则平均）。** 在上述紧集上，新 Hamilton 函数
$\widehat H_\varepsilon=H_\varepsilon\circ\Phi_S^\varepsilon$ 满足
$$
 \widehat H_\varepsilon(\theta,I)=H_0(I)+\varepsilon F_0(I)
                                 +\varepsilon^2 R_\varepsilon(\theta,I),
 \tag{38.4}
$$
其中 $R_\varepsilon$ 在 $\varepsilon\to0$ 时有统一的 $C^1$ 界。于是只要变换后的真实轨迹在该紧集内，动作量满足
$$
 |I(t)-I(0)|\le C\varepsilon^2 |t| .
 \tag{38.5}
$$

**证明。** 对任意光滑函数 $G$，沿 $\Phi_S^s$ 的导数为 $\{G,S\}\circ\Phi_S^s$，因此两次积分得到精确公式
$$
 G\circ\Phi_S^\varepsilon
 =G+\varepsilon\{G,S\}
  +\varepsilon^2\int_0^1(1-v)\{\{G,S\},S\}
                               \circ\Phi_S^{v\varepsilon}dv.
$$
对 $G=H_0$ 使用此式，对 $G=F$ 使用一次积分式
$F\circ\Phi_S^\varepsilon=F+\varepsilon\int_0^1\{F,S\}\circ\Phi_S^{v\varepsilon}dv$。
代回 (38.1)，一阶项为 $F+\{H_0,S\}=F-D_\omega S=F_0$，由 (38.3) 正确消去。余项是明确的两项积分。在辅助流通过的紧区域内，光滑函数的相关导数有界，流映射连同其一阶空间导数在这个短时间段上一致有界（标准变分方程估计），故余项有统一 $C^1$ 界。由于新 Hamilton 函数是正则变换后的原函数，真实新坐标的方程为 $\dot I=-\partial_\theta\widehat H_\varepsilon=-\varepsilon^2\partial_\theta R_\varepsilon$，积分便得 (38.5)。证毕。

例如若初态动作量离 $\mathcal V$ 边界有固定正距离且在内部，对于充分小 $\varepsilon$，在 $|t|$ 至多固定常数倍 $1/|\varepsilon|$ 的时段内由 (38.5) 得 $O(|\varepsilon|)$ 动作量变化；可用首个离开紧集时刻的反证保证它在更小的内部邻域内一直适用。这里跟踪的是**变换后**的动作量，原动作量因 $\Phi_S^\varepsilon$ 为 $O(\varepsilon)$ 的近恒等变换，在同一紧区域与之相差 $O(|\varepsilon|)$。这不是关于任意长时间次序的无条件稳定结论。

## 38.3 保留无法被同一方程消去的共振

现在仍取 (38.1)，但将非零模式集合分为 $\mathcal K_{\rm res}$ 与 $\mathcal K_{\rm nr}$。假设对每个 $k\in\mathcal K_{\rm res}$，$k\cdot\omega(I)=0$ 在所研究的整个邻域成立；对 $\mathcal K_{\rm nr}$ 则有 (38.2) 的统一下界。两集合都取负号对称。定义
$$
 F_{\rm res}(\theta,I)=
    \sum_{k\in\mathcal K_{\rm res}}F_k(I)e^{ik\cdot\theta},\qquad
 S(\theta,I)=\sum_{k\in\mathcal K_{\rm nr}}
       \frac{F_k(I)}{i k\cdot\omega(I)}e^{ik\cdot\theta}.
$$
沿用定理 38.1 的精确积分证明，只是现在 $D_\omega S=F-F_0-F_{\rm res}$，故
$$
 \widehat H_\varepsilon
    =H_0+\varepsilon(F_0+F_{\rm res})+\varepsilon^2 R_\varepsilon
 \tag{38.6}
$$
且余项仍有相同的 $C^1$ 控制。共振项一般随角度变化，故相应动作量的导数在新系统中仍可能是 $O(\varepsilon)$，不能一般写成 (38.5) 的 $O(\varepsilon^2)$ 速度。

**例题 38.2（两角变量的精确一次正规形）。** 令 $H_0(I_1,I_2)=I_1+I_2$、$F=A\cos(\theta_1+\theta_2)+B\cos(\theta_1-\theta_2)$（$A,B$ 为实常数）。$\omega=(1,1)$，第二项共振，第一项非共振。取 $S=\tfrac A2\sin(\theta_1+\theta_2)$，与 (38.3) 相同，且 $S$ 只依赖角变量。辅助流中角变量不变、动作量以常速 $-\partial_\theta S$ 变化，故这次变换保持 $F$ 自身不变而精确有
$$
 H_\varepsilon\circ\Phi_S^\varepsilon
 = I_1+I_2+\varepsilon B\cos(\theta_1-\theta_2).
$$
没有二阶余项。沿此新系统，$\theta_1-\theta_2$ 恒定，$\dot I_1=\varepsilon B\sin(\theta_1-\theta_2)$、$\dot I_2=-\varepsilon B\sin(\theta_1-\theta_2)$。所以共振项可以留下非平凡的一阶变化。

在一般系统里，频率可能只在某个动作量点或超曲面上共振，而不在整个邻域一致共振；这里的简单公式 (38.6) 不能忽略这种变化。研究真正的近共振问题，需要适当改变正规形或局部尺度，而不是硬将接近零的除数代入非共振公式。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 令 $H_0(I)=\omega I$，$\omega\ne0$ 常数，$F=A\cos\theta$，$A$ 常数。求 $S$，通过辅助流的精确式直接验证此例的正规化余项恒为零。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 对 $d=1,H_0(I)=I^2/2,F=\cos\theta$，在 $I\in[1,2]$ 的邻域求消角的 $S$，并求 $\{H_0,S\}$ 与 $\{F,S\}$。说明为什么不应把同一公式当作 $I=0$ 附近的光滑变换。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对例题 38.2，求新系统中 $I_1+I_2$ 与 $I_1-I_2$ 的导数，并指出它们何时保持常值。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 在定理38.1 条件下，对固定 $T>0$ 且新轨迹在所述紧集内的 $|t|\le T/|\varepsilon|$，证明新动作量及原动作量相对于各自初值都相差 $O(|\varepsilon|)$。明确第二结论所用的近恒等变换事实。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 展开 $H_\varepsilon\circ\Phi_S^\varepsilon$ 到二阶，证明在 (38.3) 的非共振情形，二阶系数可写成
$\frac12\{F,S\}+\frac12\{F_0,S\}$。在第38.1题的特殊情形核对它为零。

</div>
