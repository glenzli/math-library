# 第一百七十五章 锚定 Tikhonov 前向后向分裂的移动零点选择

前两章证明极大单调算子的静态正则路径及动态近端跟踪。若原算子是一个可计算预解的多值部分与一个可直接计算的单值部分之和，把两者一起做隐式求解未必经济。本章在单值部分余强单调（cocoercive）的条件下，将锚定正则项保留在隐式一侧，而对单值项做显式前向步。由非扩张前向映射和强单调预解的乘积，仍可证明移动零点的强选择及量化误差证书。

## 175.1 和算子的极大单调性和静态锚点

令 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 为 $\beta$-余强单调映射，$\beta>0$，即

$$
\langle Bx-By,x-y\rangle\ge\beta\|Bx-By\|^2.
$$

这蕴含单调性，也蕴含 $\beta^{-1}$-Lipschitz 性（由 Cauchy–Schwarz，非零差时约去 $\|Bx-By\|$，零差时显然）。记 $M=A+B$。由第142章的和算子结论，$M$ 极大单调；这里重述它的简单证明，也供下一章一般单调 Lipschitz 的情形使用。若 $B$ 的 Lipschitz 常数为 $L_B<\infty$，选 $\lambda>0$ 使 $\lambda L_B<1$。对给定 $v\in H$，方程 $x+\lambda Mx\ni v$ 等价于 $x=J_{\lambda A}(v-\lambda Bx)$，右端是严格收缩（预解非扩张），故 Banach 定理给唯一不动点。于是 $I+\lambda M$ 满射，结合 $M$ 单调及第139章 Minty 定理，知 $M$ 极大单调。

假设 $Z=\{x:0\in A x+B x\}$ 非空，给定锚点 $a\in H$，令 $z_*=P_Za$、$D=\|z_*-a\|$。由第173章对 $M$ 的结论，对每个 $\varepsilon>0$，静态正则路径点 $z_\varepsilon$ 由

$$
0\in A z_\varepsilon+Bz_\varepsilon+\varepsilon(z_\varepsilon-a)
$$

唯一确定，且 $z_\varepsilon\to z_*$ 强收敛；路径满足相对参数漂移界

$$
\|z_\varepsilon-z_\delta\|\le
D\frac{|\varepsilon-\delta|}{\max(\varepsilon,\delta)} .
$$

不要求 $Z$ 为单点，也不要求 $A$ 是次微分算子。

## 175.2 一次前向后向步及其线性收缩

给定步长 $0<\tau\le2\beta$，对固定 $\varepsilon>0$ 取隐式正则前向后向方程

$$
0\in A y+B x+\varepsilon(y-a)+(y-x)/\tau .
$$

它只需计算 $Bx$，并调用 $A$ 的预解：

$$
T_{\tau,\varepsilon}x=
J_{\frac{\tau}{1+\tau\varepsilon}A}
\left(\frac{x-\tau Bx+\tau\varepsilon a}{1+\tau\varepsilon}\right).
$$

由余强单调性，

$$
\|(x-\tau Bx)-(y-\tau By)\|^2
\le\|x-y\|^2-\tau(2\beta-\tau)\|Bx-By\|^2
\le\|x-y\|^2.
$$

所以前向映射在该步长范围内非扩张。接着应用预解非扩张和输入缩放，得到

$$
\boxed{\|T_{\tau,\varepsilon}x-T_{\tau,\varepsilon}y\|
\le q\|x-y\|,\qquad q=(1+\tau\varepsilon)^{-1}<1.}
$$

把 $y=x=z_\varepsilon$ 代入隐式方程，恰为静态正则方程。因此 $T_{\tau,\varepsilon}z_\varepsilon=z_\varepsilon$，它也是唯一不动点。这里锚定线性项在隐式侧，因而对收缩起决定作用的是 $1+\tau\varepsilon$，而非一个需要跨步额外保持正性的显式因子 $1-\tau\varepsilon$。固定 $\varepsilon$ 重复该前向后向映射，可从任意初值按 $q^k$ 逼近正则解。

## 175.3 不精确后向求解的残差尺度

实际算法可能只求得候选 $x_{k+1}$ 与某个 $w_{k+1}\in A x_{k+1}$。设其真实图方程残差为

$$
r_k=w_{k+1}+Bx_k+\varepsilon_k(x_{k+1}-a)
+(x_{k+1}-x_k)/\tau_k,\qquad \|r_k\|\le\rho_k .
$$

令 $y=T_{\tau_k,\varepsilon_k}x_k$ 为精确步，取 $w_y\in Ay$ 使精确方程成立。两关系相减：显式的 $Bx_k$ 完全相消，

$$
r_k=w_{k+1}-w_y+(\varepsilon_k+1/\tau_k)(x_{k+1}-y).
$$

与位移 $x_{k+1}-y$ 取内积，利用 $A$ 单调性，再由 Cauchy–Schwarz，得到

$$
\boxed{\|x_{k+1}-T_{\tau_k,\varepsilon_k}x_k\|
\le \tau_k q_k \rho_k,\quad q_k=(1+\tau_k\varepsilon_k)^{-1}.}
$$

这与第174章整体隐式近端的残差尺度完全一致，但实际只要求对 $A$ 的图建立见证。若计算 $Bx_k$ 时也发生近似误差，可把该误差并入上述图方程的实际残差上界；只有确实控制相应原始 $Bx_k$ 后，证书才针对原问题。

## 175.4 移动目标选择及多项式日程

令 $e_k=\|x_k-z_{\varepsilon_k}\|$、$\varepsilon_k>0$ 趋0，并允许每步在 $0<\tau_k\le2\beta$ 中改变步长。由第2–3节和第1节静态漂移界，

$$
e_{k+1}\le q_ke_k+d_k+\tau_kq_k\rho_k,\qquad
d_k=D\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)}.
$$

故在

$$
\sum_k(1-q_k)=\infty,\qquad
d_k/(1-q_k)\to0,\qquad \rho_k/\varepsilon_k\to0
$$

的条件下，由第174章标量跟踪引理（对任意阈值 $\eta>0$ 使尾部扰动 $\le\eta(1-q_k)$，再对超阈值非负部分连乘），因 $\tau_k q_k/(1-q_k)=1/\varepsilon_k$，得 $e_k\to0$。再由静态选择得到

$$
\boxed{x_k\longrightarrow P_Za\quad\text{强收敛于 }H.}
$$

一个适用的日程为 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$、$0<r<1$、$0<\tau_{\min}\le\tau_k\le2\beta$。第174章的计算给 $1-q_k\ge c(k+1)^{-r}$、$d_k\le Dr/(k+1)$，所以收缩量累计发散、漂移比例趋零。只要 $\rho_k=o(\varepsilon_k)$，完整选择成立。

若进一步 $\rho_k=O((k+1)^{-1})$，则扰动 $d_k+\tau_kq_k\rho_k=O((k+1)^{-1})$。由第174章的多项式递推，$e_k=O((k+1)^{r-1})$。如果 $A+B$ 满足第173章静态局部零点误差界，则 $\|z_{\varepsilon_k}-z_*\|=O((k+1)^{-r/2})$，从而 $r=2/3$ 给 $O(k^{-1/3})$ 的总误差上界；若零点唯一，静态界为 $O((k+1)^{-r})$，$r=1/2$ 给 $O(k^{-1/2})$。这些来自移动态收缩和静态误差的合成，不声称已达到整个前向后向算法类的最优复杂度。

## 175.5 一个可以直接核对的非唯一解例子

令 $H=\mathbb R^d$，$A=N_C$，其中 $C$ 为非空闭凸集；$B=\nabla g$，$g$ 为凸可微且梯度余强单调的目标。则 $Z=\arg\min_{x\in C}g(x)$（若非空），因为凸一阶不等式与法锥最优性条件等价。法锥预解为投影且对任意正尺度不变，所以锚定前向后向步简化为

$$
x_{k+1}=P_C\left(\frac{x_k-\tau_k\nabla g(x_k)+\tau_k\varepsilon_k a}
{1+\tau_k\varepsilon_k}\right).
$$

一个显式特例为 $C=H=\mathbb R^2$、$g(x)=\lambda x_1^2/2$，$\lambda>0$，$B(x)=(\lambda x_1,0)$。该映射 $\beta=1/\lambda$ 余强单调，$Z=\{(0,x_2):x_2\in\mathbb R\}$，锚点 $a=(a_1,a_2)$ 的最近零点为 $(0,a_2)$。静态解为

$$
z_\varepsilon=(\varepsilon a_1/(\lambda+\varepsilon),a_2).
$$

算法的第二坐标精确满足 $x_{k+1,2}-a_2=q_k(x_{k,2}-a_2)$，故由累计收缩得到趋 $a_2$；第一坐标按统一跟踪定理趋0。这展示了正则项选定最优集合中的一个点，而无锚定的普通前向步会使第二坐标保留初值。

余强单调性是上述单次前向非扩张估计的核心。一些单调 Lipschitz 映射（例如旋转的反对称线性算子）不满足任何正的余强单调常数，因而单次前向步骤可以放大距离。下一章将用第二次前向校正处理这一更一般的情况。

## 习题

<div data-mb-exercise="ch175-ex01">

证明余强单调蕴含 Lipschitz 性，并用收缩方程和 Minty 定理证明 $A+B$ 的极大单调性。

</div>

<div data-mb-exercise="ch175-ex02">

推导锚定前向后向映射、收缩因子，验证静态正则点是其唯一不动点。

</div>

<div data-mb-exercise="ch175-ex03">

建立实际图方程残差的位置误差证书，解释显式 $Bx_k$ 项的相消。

</div>

<div data-mb-exercise="ch175-ex04">

证明可变尺度跟踪的强选择；验证多项式日程的条件并给出量化误差合成。

</div>

<div data-mb-exercise="ch175-ex05">

将方法应用于约束凸优化，计算给定二维非唯一解示例的静态路径及第二坐标选择机制。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十五章)
