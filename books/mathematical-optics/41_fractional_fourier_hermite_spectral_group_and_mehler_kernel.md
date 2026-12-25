# 第四十一章　Fourier 变换怎样从谐振子谱自然地延伸为任意实角度的酉变换

第三十七章用 Hermite 本征函数描述旁轴方程经过尺度变换后的振子谱。现在暂时离开具体传播坐标，单独研究 $L^2(\mathbb R)$ 上的一个数学问题：通常 Fourier 变换可将第 $n$ 个 Hermite 函数乘上 $(-i)^n$。若把这个相位改成 $e^{-in\alpha}$（$\alpha$ 为任意实数），就得到一族连接恒等变换、Fourier 变换和反射的连续酉群。本章先用谱定义建立这一分数 Fourier 变换，再通过 Gaussian 积分求 $\alpha$ 在 $0,\pi$ 之间的精确积分核，明确奇数半圈和端点的相位约定。

## 41.1　由 Hermite 基定义分数 Fourier 群

沿用第三十七章的一维归一 Hermite 函数 $h_n(x)$，$n=0,1,\ldots$。它们在 $L^2(\mathbb R)$ 中构成完备正交归一基，满足 $\tfrac12(-\partial_x^2+x^2)h_n=(n+\tfrac12)h_n$。单位化 Fourier 变换取
$$
 (\mathcal Ff)(x)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-ixy}f(y)\,dy
$$
（先对可积平方可积函数，再由 Plancherel 延拓）。定义数算子 $\mathcal N$ 通过 $\mathcal N h_n=n h_n$，其自伴域为 $\{f:\sum n^2|\langle h_n,f\rangle|^2<\infty\}$；它等于谐振子减去常数 $1/2$。

**定义 41.1（分数 Fourier 变换）。** 对 $\alpha\in\mathbb R$，定义
$$
 \mathcal U_\alpha f=\sum_{n=0}^\infty
           e^{-in\alpha}\langle h_n,f\rangle h_n .
 \tag{41.1}
$$
级数在 $L^2$ 中收敛。这里采用数算子的指数而不是完整振子的指数，差别是全局相位 $e^{-i\alpha/2}$；在同一约定内它们不能混用。

**定理 41.2（酉群与三个特殊角）。** 对任意 $\alpha,\gamma$，
$$
 \mathcal U_{\alpha+\gamma}=\mathcal U_\alpha\mathcal U_\gamma,\qquad
 \mathcal U_\alpha^*=\mathcal U_{-\alpha},\qquad
 \mathcal U_{\alpha+2\pi}=\mathcal U_\alpha .
 \tag{41.2}
$$
该群在 $L^2$ 中关于 $\alpha$ 强连续，并且 $\mathcal U_0=I$、$\mathcal U_{\pi/2}=\mathcal F$、$\mathcal U_\pi f(x)=f(-x)$。

**证明。** 正交基展开中各相位模一，故 $\mathcal U_\alpha$ 保持范数，而且其逆是 $\mathcal U_{-\alpha}$，得到酉性；逐系数相乘即群性质及周期。强连续为
$\|\mathcal U_{\alpha+h}f-\mathcal U_\alpha f\|^2
=\sum_n|e^{-inh}-1|^2|\langle h_n,f\rangle|^2\to0$
（由单项趋零及平方可和支配）。
$\mathcal U_0=I$ 显然。Hermite 函数由 Gaussian 地板态 $h_0=\pi^{-1/4}e^{-x^2/2}$ 经升算子 $A^\dagger=(x-\partial_x)/\sqrt2$ 构成；$\mathcal Fh_0=h_0$ 可由 Gaussian Fourier 积分直接检查。利用 $\mathcal F(xf)=i\partial_x\mathcal Ff$、$\mathcal F(\partial_xf)=ix\mathcal Ff$，得 $\mathcal F A^\dagger=-i A^\dagger\mathcal F$，故逐阶有 $\mathcal F h_n=(-i)^n h_n$。完备性及两算子有界性给 $\mathcal U_{\pi/2}=\mathcal F$。Hermite 奇偶性 $h_n(-x)=(-1)^n h_n(x)$ 同样由升算子递推给出，故 $\mathcal U_\pi$ 为反射。证毕。

## 41.2　把积分核候选写成相位乘法与 Fourier 的组合

当 $0<\alpha<\pi$，定义候选积分算子
$$
 (\mathcal K_\alpha f)(x)=\frac{e^{i(\alpha/2-\pi/4)}}{\sqrt{2\pi\sin\alpha}}
   \int_{\mathbb R}
   \exp\!\left(\frac i2[(x^2+y^2)\cot\alpha-2xy\csc\alpha]\right)
   f(y)\,dy ,
 \tag{41.3}
$$
先对 Schwartz 函数定义。由于 $\sin\alpha>0$，实平方根取正。写 $M_\alpha f(y)=e^{iy^2\cot\alpha/2}f(y)$，再设实正比例的单位化扩张 $\mathcal D_s g(x)=s^{-1/2}g(x/s)$（$s>0$），则
$$
 \mathcal K_\alpha
 =e^{i(\alpha/2-\pi/4)} M_\alpha\mathcal D_{\sin\alpha}\mathcal F M_\alpha.
 \tag{41.4}
$$
两个相位乘法、扩张和 Fourier 都是酉，故候选算子唯一延拓为 $L^2$ 上酉算子。在 $\alpha=\pi/2$ 核退化为通常 Fourier 核，常数相位为一。我们仍需证明它与按 Hermite 系数定义的 $\mathcal U_\alpha$ 完全一致，而不能只根据它在某个角度的取值推断。

## 41.3　Gaussian 生成函数验证 Mehler 积分核

Hermite 函数的生成函数为
$$
 g_t(y)=\pi^{-1/4}e^{-y^2/2+\sqrt2ty-t^2/2}
       =\sum_{n=0}^\infty\frac{t^n}{\sqrt{n!}}\,h_n(y).
 \tag{41.5}
$$
可以从升算子构造推出它：$(\partial_t-\!A^\dagger_y)g_t=0$，$g_0=h_0$，反复取 $t$ 在零处的导数即得系数；级数在 $L^2$ 中收敛，因为平方范数系数和为 $e^{|t|^2}$。这里 $t$ 为复参数，与分数角 $\alpha$ 不同。

**定理 41.3（分数 Fourier 的 Mehler 核）。** 对 $0<\alpha<\pi$，有 $\mathcal U_\alpha=\mathcal K_\alpha$，即 (41.3) 是该谱群在这一开区间的积分表示。

**证明。** 将 (41.5) 的 Gaussian 代入候选核。关于 $y$ 的指数部分为 $-Ay^2/2+By$，其中
$$
 A=1-i\cot\alpha,\quad
 B=\sqrt2t-ix\csc\alpha,\qquad \operatorname{Re}A=1>0.
$$
使用复 Gaussian 积分 $\int e^{-Ay^2/2+By}dy=\sqrt{2\pi}\,A^{-1/2}e^{B^2/(2A)}$，平方根在 $\operatorname{Re}A>0$ 取正实轴上为正的解析支（实正 $A$、实 $B$ 的积分配方后，可由解析延拓到此支）。由于
$A=e^{i(\alpha-\pi/2)}/\sin\alpha$，候选核的相位因子恰使 $e^{i(\alpha/2-\pi/4)}(\sin\alpha\cdot A)^{-1/2}=1$。将 $A^{-1}=i\sin\alpha\,e^{-i\alpha}$ 和 $B$ 展开，得到
$$
 i x^2\cot\alpha/2-t^2/2+B^2/(2A)
   =-x^2/2+\sqrt2 e^{-i\alpha}tx-e^{-2i\alpha}t^2/2.
$$
故 $\mathcal K_\alpha g_t=g_{e^{-i\alpha}t}$。由 $L^2$ 中的生成级数与算子有界性，在 $t=0$ 逐阶比较系数，得 $\mathcal K_\alpha h_n=e^{-in\alpha}h_n$。Hermite 基完备，两酉算子相等。证毕。

这是谱群的精确积分核，核本身模长不衰减，故一般 $L^2$ 输入不应假设原积分逐点绝对收敛；(41.4) 或 $L^2$ 延拓给出它的严格含义。对负角采用伴随与周期性，例如 $-\pi<\alpha<0$ 的核由正角 $-\alpha$ 的核取共轭、交换变量得到。对于其他角度用 (41.2) 和 $\mathcal U_\pi$ 的反射关系延拓。$\alpha$ 为 $\pi$ 的整数倍时，$\sin\alpha=0$，(41.3) 的普通核表示失效，但谱群本身仍连续（对应恒等或反射，而不是实际奇异的算子）。

**例题 41.4（地板态与一阶态）。** 对 $h_0$，所有角度下 $\mathcal U_\alpha h_0=h_0$；而对 $h_0+h_1$ 的叠加，输出为 $h_0+e^{-i\alpha}h_1$。强度因此含依赖 $\cos\alpha$ 的交叉项，说明各模式的相位可以因共同变换而改变叠加强度，即使每个单一模态自身强度不变。

## 习题

<div data-mb-exercise="ch41-ex01">

**练习 41.1。** 直接从谱定义证明 $\mathcal U_\alpha\mathcal U_{-\alpha}=I$，并证明 $\mathcal U_{3\pi/2}=\mathcal F^{-1}$。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2。** 对输入 $(h_0+h_2)/\sqrt2$，求 $\alpha=0,\pi/4,\pi/2,\pi$ 的输出，并指出哪一个角度时强度交叉项恰消失。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3。** 从 (41.4) 直接证明积分候选 $\mathcal K_\alpha$ 为酉算子，并指出 $\alpha=\pi/2$ 时各因子如何化简。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4。** 在 (41.3) 中只取输入 $h_0$，完成一次复 Gaussian 积分，显式验证候选核使 $h_0$ 保持不变。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5。** 对 $\sum n^2|\langle h_n,f\rangle|^2<\infty$ 的输入，证明 $\alpha\mapsto\mathcal U_\alpha f$ 的 $L^2$ 导数存在且为 $-i\mathcal N\mathcal U_\alpha f$。

</div>
