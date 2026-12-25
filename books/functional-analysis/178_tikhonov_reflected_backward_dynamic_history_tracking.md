# 第一百七十八章 反射前向后向法的动态 Tikhonov 选择与历史残差证书

上一章固定正则强度时的历史能量随迭代收缩。现在让正则强度渐趋零，以便最终选择离锚点最近的原零点，并允许预解内部求解存在误差。主要新困难在于历史能量含两个位置和一个交叉项，不能直接套用普通距离的三角不等式。本章先将其写成平方完成的形式，建立针对目标移动和位置扰动的连续性，再获得动态跟踪递推。

## 178.1 两历史点能量的平方完成

保持上章的 $A,B,a,L$ 和固定步长 $0<\tau<1/(2L)$，记 $t=\tau L<1/2$、$\nu=1/2-t$。对任意 $u,v,z\in H$，令 $d=u-v,b=Bu-Bv$，定义历史误差的平方根

$$
\begin{aligned}
\Phi_z(u,v)^2
&=\|u-z\|^2-2\tau\langle b,u-z\rangle+\tfrac12\|d\|^2\\
&=\|u-z-\tau b\|^2+g(u,v),\\
g(u,v)&=\tfrac12\|u-v\|^2-\tau^2\|Bu-Bv\|^2 .
\end{aligned}
$$

由于 Lipschitz 条件，$g(u,v)\ge c\|u-v\|^2$，$c=1/2-t^2>0$，所以 $\Phi_z$ 良定义。它等于第177章 $\sqrt{\mathcal H_k(z)}$ 当 $u=x_k,v=x_{k-1}$。还可把它看成乘积空间 $H\times\mathbb R$ 中向量 $(u-z-\tau b,\sqrt{g(u,v)})$ 的范数。

首先，若两个历史位置固定而目标由 $z$ 变为 $z'$，只有第一分量发生平移，因此反三角不等式给

$$
\boxed{|\Phi_z(u,v)-\Phi_{z'}(u,v)|\le\|z-z'\|.}
$$

这个目标连续性常数恰为1，不因正则强度减小而恶化；它不需要假设 $\Phi$ 对任意两个历史对满足整体三角不等式。

## 178.2 新位置扰动的统一控制

保持旧位置 $v$ 固定，比较两个新位置 $u,u'$。记 $d'=u'-v$、$b'=Bu'-Bv$。由范数平方差公式及 Lipschitz 性，

$$
|g(u,v)-g(u',v)|
\le(\tfrac12+t^2)(\|d\|+\|d'\|)\|u-u'\|.
$$

若 $\|d\|+\|d'\|>0$，将此差除以 $\sqrt{g(u,v)}+\sqrt{g(u',v)}\ge\sqrt c(\|d\|+\|d'\|)$，得

$$
|\sqrt{g(u,v)}-\sqrt{g(u',v)}|
\le\frac{\tfrac12+t^2}{\sqrt{\tfrac12-t^2}}\|u-u'\|.
$$

若两位移都零则结论显然。第一分量的差是 $(u-u')-\tau(Bu-Bu')$，范数至多 $(1+t)\|u-u'\|$。利用乘积空间反三角不等式，得

$$
\boxed{|\Phi_z(u,v)-\Phi_z(u',v)|\le C_t\|u-u'\|,\quad
C_t=\sqrt{(1+t)^2+\frac{(\frac12+t^2)^2}{\frac12-t^2}}.}
$$

该常数只依赖固定步长与 Lipschitz 上界，不依赖目标、历史位置或当前正则参数。这是下一节将预解的普通位置误差转为历史误差时所需的定量工具。

## 178.3 动态更新与不精确图关系

设 $\varepsilon_k>0$ 为给定正则序列，令精确的下一位置 $y_k$ 为第177章反射前向后向公式应用于 $(x_k,x_{k-1},\varepsilon_k)$ 所得位置。实际位置 $x_{k+1}$ 可由不精确预解给出；假设同时提供 $w_{k+1}\in A x_{k+1}$，使

$$
r_k=w_{k+1}+2Bx_k-Bx_{k-1}
+\varepsilon_k(x_{k+1}-a)+(x_{k+1}-x_k)/\tau,
\qquad\|r_k\|\le\rho_k .
$$

精确位置 $y_k$ 有相同输入和参数的零残差方程。两方程相减，以 $x_{k+1}-y_k$ 取内积，$A$ 的单调性给

$$
\boxed{\|x_{k+1}-y_k\|\le \frac{\tau}{1+\tau\varepsilon_k}\rho_k.}
$$

若差为零自然成立；若非零，利用 Cauchy–Schwarz 后将差范数约去即可。这里两个输入前向值在相减时恰消去，不需要额外余强单调性。

记 $z_k=z_{\varepsilon_k}$ 为 $A+B+\varepsilon_k(I-a)$ 的静态零点、$z_*=P_Za$、$D_0=\|a-z_*\|$。目标历史误差设为 $E_k=\Phi_{z_k}(x_k,x_{k-1})$。固定第 $k$ 步的正则强度，第177章给精确候选 $\Phi_{z_k}(y_k,x_k)\le q_{\varepsilon_k} E_k$，其中

$$
\gamma_\varepsilon=\min\left(\frac{2\tau\varepsilon}{1+t},
\frac{\nu}{\frac12+t}\right),\qquad
q_\varepsilon=(1+\gamma_\varepsilon)^{-1/2}.
$$

先用第2节允许位置扰动，再用第1节允许目标变化，结合第173章静态路径的相对参数界，得到

$$
\boxed{E_{k+1}\le q_{\varepsilon_k}E_k
+D_0\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)}
+\frac{C_t\tau}{1+\tau\varepsilon_k}\rho_k.}
$$

这条递推具有与第174章相同的标量跟踪形式，但其误差变量已包含相邻迭代点。它只对固定步长 $\tau$ 建立；若每步更换步长，历史能量本身的系数也变动，需另加控制。

## 178.4 弱化正则的强选择和定量日程

设 $\varepsilon_k\to0$，累计收缩 $\sum_k(1-q_{\varepsilon_k})=\infty$，且上面两个加性扰动之和除以 $1-q_{\varepsilon_k}$ 趋零。第174章的标量跟踪引理给 $E_k\to0$。由第177章历史能量的正下界，

$$
\|x_k-z_k\|\le (1-t)^{-1/2}E_k,\qquad
\|x_k-x_{k-1}\|\le\nu^{-1/2}E_k .
$$

因此 $x_k-z_k\to0$，再由第173章静态强选择，得到 $x_k\to z_*$ 强收敛。

一个明确日程是 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$，其中 $0<r<1$。因为 $\gamma_\varepsilon\ge c_0\varepsilon$ 当 $0<\varepsilon\le\varepsilon_0$（可取 $c_0=\min(2\tau/(1+t),\nu/((1/2+t)\varepsilon_0))$），且 $\gamma_\varepsilon$ 有界，由等式

$$
1-q_\varepsilon=
\frac{\gamma_\varepsilon}{\sqrt{1+\gamma_\varepsilon}(1+\sqrt{1+\gamma_\varepsilon})}
$$

知 $1-q_{\varepsilon_k}\ge c_1\varepsilon_k$ 对某固定 $c_1>0$ 成立。累计收缩发散；静态漂移为 $O((k+1)^{-1})$，其与收缩比趋0，所以 $\rho_k=o(\varepsilon_k)$ 足以强选择。若进一步 $\rho_k=O((k+1)^{-1})$，则第174章的定量递推给 $E_k=O((k+1)^{r-1})$。这可直接用归纳比较序列 $M(k+1)^{r-1}$ 验证：缩减项 $c_1\varepsilon_k M(k+1)^{r-1}$ 为正的 $M$ 倍 $(k+1)^{-1}$，足以压住漂移和误差项；而比较序列自身相邻下降为 $O(M(k+1)^{r-2})=o(M/(k+1))$，选择足够大的 $M$ 即可。

若还满足第173章在 $z_*$ 邻域的局部零点误差界，则 $\|z_k-z_*\|=O(\sqrt{\varepsilon_k})$，故在以上定量日程下

$$
\|x_k-z_*\|=O((k+1)^{r-1}+(k+1)^{-r/2}).
$$

平衡两个幂次可取 $r=2/3$，得到此一般估计中的 $O((k+1)^{-1/3})$。若静态路径在额外结构下有更快的 $O(\varepsilon)$ 率，动态日程可重新平衡，不能把此保守率视为所有具体问题的实际速度。

## 178.5 原算子图残差及一个非唯一零点实例

由第3节实际图关系，

$$
w_{k+1}+Bx_{k+1}
=r_k-\frac{x_{k+1}-x_k}{\tau}
+(Bx_{k+1}-Bx_k)-(Bx_k-Bx_{k-1})
-\varepsilon_k(x_{k+1}-a)
$$

是 $(A+B)x_{k+1}$ 的一个确切图元素。它的范数上界为

$$
\rho_k+(1/\tau+L)\|x_{k+1}-x_k\|
+L\|x_k-x_{k-1}\|+\varepsilon_k\|x_{k+1}-a\|.
$$

这由实际残差、相邻移动和正则偏置组成。在第4节强选择条件下，各项皆趋零，因为实际位置有界、历史差趋0，且 $\rho_k=o(\varepsilon_k)$ 在所给具体日程下趋零。注意此上界控制到零的图残差，不独自保证离指定最近零点的距离；后者还需静态路径与历史跟踪证明。

例如 $H=\mathbb R^3$、$A=0$、$B(x_1,x_2,x_3)=(-x_2,x_1,0)$，锚点 $a=(1,-2,3)$。则 $Z$ 是第三坐标轴，最近点为 $(0,0,3)$。静态方程 $(B+\varepsilon I)z=\varepsilon a$ 显式给

$$
z_\varepsilon=\left(\frac{\varepsilon^2-2\varepsilon}{1+\varepsilon^2},
\frac{-2\varepsilon^2-\varepsilon}{1+\varepsilon^2},3\right).
$$

其到最近点的距离为 $\sqrt5\,\varepsilon/\sqrt{1+\varepsilon^2}=O(\varepsilon)$。所以对这个实例，固定 $\tau<1/2$，取日程 $r=1/2$、$\rho_k=O((k+1)^{-1})$，历史误差和静态误差都为 $O((k+1)^{-1/2})$，比一般误差界所得保守速度更好。整个过程可从任意两个初始历史位置开始。

## 习题

<div data-mb-exercise="ch178-ex01">

将历史误差写成乘积空间范数，严格证明对目标的1-Lipschitz 变动界。证明对固定旧位置的新位置扰动界 $C_t$。

</div>

<div data-mb-exercise="ch178-ex02">

由不精确预解的图残差得到普通位置误差上界，并将其同目标连续性和固定正则收缩合成历史跟踪递推。

</div>

<div data-mb-exercise="ch178-ex03">

推导幂次日程上的累计收缩及漂移阶，证明 $\rho_k=o(\varepsilon_k)$ 给最近零点强选择。若求解误差为 $O((k+1)^{-1})$，求定量历史误差率。

</div>

<div data-mb-exercise="ch178-ex04">

建立原和算子的确切图残差证书。结合静态局部误差界，说明为何一般日程在 $r=2/3$ 平衡两误差并得 $O((k+1)^{-1/3})$。

</div>

<div data-mb-exercise="ch178-ex05">

对第5节三维旋转例求静态正则解及其到最近零点的精确距离；在 $r=1/2$ 的日程中证明 $O((k+1)^{-1/2})$ 的绝对位置误差界。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十八章)
