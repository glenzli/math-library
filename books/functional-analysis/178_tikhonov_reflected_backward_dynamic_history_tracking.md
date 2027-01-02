# 第一百七十八章 反射前向后向法的动态 Tikhonov 选择与历史残差证书

上一章建立了固定正则化强度下的历史能量收缩估计。本章研究正则化参数趋于零且允许非精确预解的动态反射前向后向方法。通过对包含交叉项的历史能量配方，分别建立对目标变化及新位置扰动的 Lipschitz 估计，进而给出动态跟踪递推与强收敛选择定理。

## 178.1 两历史点能量的平方完成

沿用上一章的 $A,B,a,L$ 和固定步长 $0<\tau<1/(2L)$，记 $t=\tau L<1/2$、$\nu=1/2-t$。对任意 $u,v,z\in H$，令 $d=u-v,b=Bu-Bv$，定义历史误差的平方根

$$
\begin{aligned}
\Phi_z(u,v)^2
&=\|u-z\|^2-2\tau\langle b,u-z\rangle+\tfrac12\|d\|^2\\
&=\|u-z-\tau b\|^2+g(u,v),\\
g(u,v)&=\tfrac12\|u-v\|^2-\tau^2\|Bu-Bv\|^2 .
\end{aligned}
$$

由 Lipschitz 条件，$g(u,v)\ge c\|u-v\|^2$，$c=1/2-t^2>0$，故 $\Phi_z$ 有定义；它等于第177章的历史能量平方根 $\sqrt{\mathcal H_k(z)}$，其中 $u=x_k,v=x_{k-1}$。进一步，该量可表示为乘积空间 $H\times\mathbb R$ 中向量 $(u-z-\tau b,\sqrt{g(u,v)})$ 的范数。

首先，若两个历史位置固定而目标由 $z$ 变为 $z'$，只有第一分量发生平移，因此逆三角不等式给

$$
\boxed{|\Phi_z(u,v)-\Phi_{z'}(u,v)|\le\|z-z'\|.}
$$

该 Lipschitz 常数为1，与正则化强度无关；它无须假设 $\Phi$ 对任意两个历史对满足三角不等式。

## 178.2 新位置扰动的统一控制

保持旧位置 $v$ 固定，比较两个当前位置 $u,u'$。记 $d'=u'-v$、$b'=Bu'-Bv$。由范数平方差公式及 Lipschitz 性，

$$
|g(u,v)-g(u',v)|
\le(\tfrac12+t^2)(\|d\|+\|d'\|)\|u-u'\|.
$$

若 $\|d\|+\|d'\|>0$，利用平方根的差恒等式，将上式除以 $\sqrt{g(u,v)}+\sqrt{g(u',v)}\ge\sqrt c(\|d\|+\|d'\|)$，得

$$
|\sqrt{g(u,v)}-\sqrt{g(u',v)}|
\le\frac{\tfrac12+t^2}{\sqrt{\tfrac12-t^2}}\|u-u'\|.
$$

若两个位移均为零则结论显然。第一分量的差是 $(u-u')-\tau(Bu-Bu')$，范数至多 $(1+t)\|u-u'\|$。利用乘积空间逆三角不等式，得

$$
\boxed{|\Phi_z(u,v)-\Phi_z(u',v)|\le C_t\|u-u'\|,\quad
C_t=\sqrt{(1+t)^2+\frac{(\frac12+t^2)^2}{\frac12-t^2}}.}
$$

该常数只依赖固定步长与 Lipschitz 上界，不依赖目标、历史位置或当前正则参数。下节将利用该估计把预解的普通位置误差转为历史误差。

## 178.3 动态更新与不精确图关系

设 $\varepsilon_k>0$ 为给定正则化参数序列，令精确的下一位置 $y_k$ 为第177章反射前向后向公式应用于 $(x_k,x_{k-1},\varepsilon_k)$ 所得位置。实际更新点 $x_{k+1}$ 可由不精确预解得到；要求同时具有 $w_{k+1}\in A x_{k+1}$，使

$$
r_k=w_{k+1}+2Bx_k-Bx_{k-1}
+\varepsilon_k(x_{k+1}-a)+(x_{k+1}-x_k)/\tau,
\qquad\|r_k\|\le\rho_k .
$$

精确位置 $y_k$ 有相同输入和参数的零残差方程。两方程相减，以 $x_{k+1}-y_k$ 取内积，$A$ 的单调性给出

$$
\boxed{\|x_{k+1}-y_k\|\le \frac{\tau}{1+\tau\varepsilon_k}\rho_k.}
$$

当误差为零时不等式显然成立；若非零，利用 Cauchy–Schwarz 后除以误差范数。这里两个输入前向算子的取值在相减时抵消，无须额外余强单调性。

记 $z_k=z_{\varepsilon_k}$ 为 $A+B+\varepsilon_k(I-a)$ 的静态零点、$z_*=P_Za$、$D_0=\|a-z_*\|$。目标历史误差设为 $E_k=\Phi_{z_k}(x_k,x_{k-1})$。固定第 $k$ 步的正则化强度，第177章表明精确候选点满足 $\Phi_{z_k}(y_k,x_k)\le q_{\varepsilon_k} E_k$，其中

$$
\gamma_\varepsilon=\min\left(\frac{2\tau\varepsilon}{1+t},
\frac{\nu}{\frac12+t}\right),\qquad
q_\varepsilon=(1+\gamma_\varepsilon)^{-1/2}.
$$

依次应用第2节的新位置误差估计和第1节的目标变化估计，结合第173章静态路径的相对参数界，得到

$$
\boxed{E_{k+1}\le q_{\varepsilon_k}E_k
+D_0\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)}
+\frac{C_t\tau}{1+\tau\varepsilon_k}\rho_k.}
$$

该递推具有与第174章相同的标量跟踪形式，但其误差变量已包含相邻迭代点。上述论证仅适用于固定步长 $\tau$ 建立；若每步更换步长，历史能量本身的系数也变动，需要进一步控制变化的范数。

## 178.4 弱化正则的强选择和定量日程

设 $\varepsilon_k\to0$，累积收缩 $\sum_k(1-q_{\varepsilon_k})=\infty$，且上述两个扰动项之和除以 $1-q_{\varepsilon_k}$ 趋于零。第174章的标量跟踪引理给 $E_k\to0$。由第177章历史能量的正下界，

$$
\|x_k-z_k\|\le (1-t)^{-1/2}E_k,\qquad
\|x_k-x_{k-1}\|\le\nu^{-1/2}E_k .
$$

因此 $x_k-z_k\to0$，再由第173章静态强收敛选择，得到 $x_k\to z_*$ 强收敛。

一个明确的参数序列是 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$，其中 $0<r<1$。因为 $\gamma_\varepsilon\ge c_0\varepsilon$ 当 $0<\varepsilon\le\varepsilon_0$（可取 $c_0=\min(2\tau/(1+t),\nu/((1/2+t)\varepsilon_0))$），且 $\gamma_\varepsilon$ 有界，由等式

$$
1-q_\varepsilon=
\frac{\gamma_\varepsilon}{\sqrt{1+\gamma_\varepsilon}(1+\sqrt{1+\gamma_\varepsilon})}
$$

知 $1-q_{\varepsilon_k}\ge c_1\varepsilon_k$ 对某固定 $c_1>0$ 成立。收缩量级数发散；静态目标的相邻位移为 $O((k+1)^{-1})$，其与收缩量之比趋于零，所以 $\rho_k=o(\varepsilon_k)$ 足以保证强收敛选择。若进一步 $\rho_k=O((k+1)^{-1})$，则第174章的定量递推给 $E_k=O((k+1)^{r-1})$。这可直接用归纳比较序列 $M(k+1)^{r-1}$ 验证：缩减项 $c_1\varepsilon_k M(k+1)^{r-1}$ 为正的 $M$ 倍 $(k+1)^{-1}$，足以控制漂移和误差项；比较序列相邻项之差为 $O(M(k+1)^{r-2})=o(M/(k+1))$，选取充分大的 $M$ 即可。

若还满足第173章在 $z_*$ 邻域的局部零点误差界，则 $\|z_k-z_*\|=O(\sqrt{\varepsilon_k})$，故在上述参数序列下

$$
\|x_k-z_*\|=O((k+1)^{r-1}+(k+1)^{-r/2}).
$$

平衡两个幂次可取 $r=2/3$，得到此一般估计中的 $O((k+1)^{-1/3})$。若静态路径在额外结构下有更快的 $O(\varepsilon)$ 率，动态正则化参数序列可重新平衡，不能把上述上界视为所有具体问题的实际收敛率。

## 178.5 原算子图残差及一个非唯一零点实例

由第3节实际图关系，

$$
w_{k+1}+Bx_{k+1}
=r_k-\frac{x_{k+1}-x_k}{\tau}
+(Bx_{k+1}-Bx_k)-(Bx_k-Bx_{k-1})
-\varepsilon_k(x_{k+1}-a)
$$

是 $(A+B)x_{k+1}$ 的一个图元素。其范数满足以下上界

$$
\rho_k+(1/\tau+L)\|x_{k+1}-x_k\|
+L\|x_k-x_{k-1}\|+\varepsilon_k\|x_{k+1}-a\|.
$$

这由实际残差、相邻移动和正则偏置组成。在第4节强选择条件下，各项皆趋零，因为实际位置有界、历史差趋0，且 $\rho_k=o(\varepsilon_k)$ 在所给具体日程下趋零。注意此上界控制到零的图残差，不独自保证离指定最近零点的距离；后者还需静态路径与历史跟踪证明。

考虑 $H=\mathbb R^3$、$A=0$、$B(x_1,x_2,x_3)=(-x_2,x_1,0)$，锚点 $a=(1,-2,3)$。则 $Z$ 是第三坐标轴，最近点为 $(0,0,3)$。静态方程 $(B+\varepsilon I)z=\varepsilon a$ 显式给

$$
z_\varepsilon=\left(\frac{\varepsilon^2-2\varepsilon}{1+\varepsilon^2},
\frac{-2\varepsilon^2-\varepsilon}{1+\varepsilon^2},3\right).
$$

其到最近点的距离为 $\sqrt5\,\varepsilon/\sqrt{1+\varepsilon^2}=O(\varepsilon)$。所以对此例，固定 $\tau<1/2$，选取参数序列 $r=1/2$、$\rho_k=O((k+1)^{-1})$，历史误差和静态误差都为 $O((k+1)^{-1/2})$，比一般误差界所得保守收敛上界更好。动态迭代可从任意两个初始历史位置开始。

## 习题

<div data-mb-exercise="ch178-ex01">

将历史误差写成乘积空间范数，严格证明关于目标的 1-Lipschitz 估计。证明对固定旧位置的新位置扰动界 $C_t$。

</div>

<div data-mb-exercise="ch178-ex02">

由不精确预解的图残差得到位置误差的上界，并将其同目标连续性和固定正则收缩合成历史跟踪递推。

</div>

<div data-mb-exercise="ch178-ex03">

推导幂型正则化序列上的累积收缩及目标变化量的阶，证明 $\rho_k=o(\varepsilon_k)$ 保证强收敛至最近零点。若求解误差为 $O((k+1)^{-1})$，求定量历史误差收敛率。

</div>

<div data-mb-exercise="ch178-ex04">

建立原和算子的确切图残差估计。结合静态局部误差界，说明为何一般参数序列在 $r=2/3$ 平衡两误差并得 $O((k+1)^{-1/3})$。

</div>

<div data-mb-exercise="ch178-ex05">

对第5节三维旋转例求静态正则解及其到最近零点的精确距离；在 $r=1/2$ 的日程中证明 $O((k+1)^{-1/2})$ 的绝对位置误差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十八章)
