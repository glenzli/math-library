# 第一百三十七章 有限非分裂抛物面的定量模相位纠错与全局稳定性

上一章得到与素数无关的极值邻域二次亏损界，但尚未说明任意小亏损的输入如何定量接近极值族。本章从纤维均方差提取逐个碰撞误差，继而把近似正交矩形方程还原为两个近似一维二阶相位方程，并通过循环周期性将其系数四舍五入到素域字符。这给一个显式依赖 $p$ 的全局稳定性界，与上一章统一局部谱隙相结合。

## 137.1 单位输入和逐个碰撞相位误差

沿用 $p\equiv3\pmod4$、$Q$、$V$、概率输入范数及亏损 $\mathfrak D$。取 $\|f\|_2=1$，记 $\Delta=\mathfrak D(f)\ge0$。由第135章的精确分解，模亏损给

$$
\sum_{u\in V}(|f(u)|^2-1)^2\le p^4\Delta.
$$

特别每点的平方模与1之差不超过 $p^2\sqrt\Delta$，而概率范数有

$$
\big\||f|-1\big\|_2
\le\big\||f|^2-1\big\|_2\le p\sqrt\Delta,
$$

其中第一不等式使用 $|r-1|\le|r^2-1|$ 对 $r\ge0$。先设 $\Delta\le1/(16p^4)$，从而每点 $|f(u)|^2\ge3/4$，不存在零模，可以定义单位相位。令 $\zeta(u)=[f(u)/|f(u)|]/[f(0)/|f(0)|]$，则 $\zeta(0)=1$，且 $|\zeta|=1$。

对某个碰撞纤维，记它有 $n$ 个有序点对、对应乘积值为 $z_1,\ldots,z_n$。精确方差恒等式

$$
n\sum_{i=1}^n|z_i|^2-\left|\sum_{i=1}^nz_i\right|^2
=\sum_{1\le i<j\le n}|z_i-z_j|^2
$$

直接由展开得到。纤维亏损非负且总和的系数为 $p^{-5}$，故任意同纤维的两个乘积 $A=f(u)f(v),B=f(u')f(v')$ 均满足 $|A-B|\le p^{5/2}\sqrt\Delta$。同时它们的模至少 $3/4$。对非零复数，三角不等式及 $||A|-|B||\le|A-B|$ 给

$$
\left|\frac{A}{|A|}-\frac B{|B|}\right|
\le\frac{2|A-B|}{\min(|A|,|B|)}.
$$

归一化整体相位不影响乘积差的模，因此设 $\varepsilon=4p^{5/2}\sqrt\Delta$，任何合法同纤维相位乘积之差都不超过 $\varepsilon$。特别第135章的正交矩形现在满足

$$
\boxed{|\zeta(x)\zeta(x+v+w)-\zeta(x+v)\zeta(x+w)|
\le\varepsilon,\qquad v\cdot w=0 .}
$$

该逐个控制是从全局方差提取出的粗但显式界；它的素数依赖是之后全局常数的主要来源之一。

## 137.2 近似分离与一致离散二阶比值

取 $g(a)=\zeta(a,0)$、$h(b)=\zeta(0,b)$，二者为单位模且在0处为1。矩形基点为0、两边沿坐标方向，给

$$
|\zeta(a,b)-g(a)h(b)|\le\varepsilon .
$$

再取 $x=(a,b)$，$v=(1,1),w=(1,-1)$。原矩形误差至多 $\varepsilon$；在四个相位中分别用 $g$ 与 $h$ 的乘积近似，每个模均一，两个二项乘积的总替换误差至多 $4\varepsilon$。因此

$$
|g(a)g(a+2)h(b)^2-g(a+1)^2h(b+1)h(b-1)|
\le5\varepsilon.
$$

除以单位模因子 $g(a+1)^2h(b)^2$，得到

$$
|G(a)-H(b)|\le5\varepsilon,\qquad
G(a)=\frac{g(a)g(a+2)}{g(a+1)^2},\quad
H(b)=\frac{h(b+1)h(b-1)}{h(b)^2}.
$$

固定 $C=H(0)$ 为单位复数，则 $|G(a)-C|\le5\varepsilon$ 对所有 $a$ 成立，而 $|H(b)-C|\le10\varepsilon$，后者可通过共同中介 $G(0)$ 获得。令 $\gamma=10\varepsilon$。从 $H(b)$ 的中心下标平移一格，说明 $g,h$ 都满足同一近似循环二阶比值方程

$$
\left|\frac{\varphi(j+2)\varphi(j)}{\varphi(j+1)^2}-C\right|\le\gamma,
\qquad j\in\mathbb F_p,\quad \varphi=g,h.
$$

这一步的关键是两条坐标相位的二次系数必须匹配：假如各自独立取一个近似二次字符而不控制共同 $C$，则合成相位未必依赖原碰撞守恒量 $Q$。

## 137.3 周期性把近似二阶比值纠正为同一素域字符

先给单位圆上的取根误差界。对于任意 $z\in S^1$，选择其最近的 $p$ 次单位根 $z_0$，写 $z/z_0=e^{i\theta}$，$|\theta|\le\pi/p$。因 $|e^{i a}-1|=2|\sin(a/2)|\ge2|a|/\pi$ 当 $|a|\le\pi$，有

$$
\boxed{|z-z_0|\le|\theta|\le\frac{\pi}{2p}|z^p-1|.}
$$

下文仅使用此界，将连续相位误差变为一个共同离散参数。

取任一 $\varphi=g,h$ 的 $p$ 周期整数延拓，定义 $l_j=\varphi(j+1)/\varphi(j)$，模一。由第2节方程 $|l_{j+1}-C l_j|\le\gamma$；归纳给 $|l_j-l_0 C^j|\le j\gamma$。在 $j=p$ 处 $l_p=l_0$，因此 $|C^p-1|\le p\gamma$。选择 $C_0$ 为 $C$ 最近的 $p$ 次单位根，得到 $|C-C_0|\le(\pi/2)\gamma$。这个选择只使用共同的 $C$，故可对 $g,h$ 同时采用。于是每一步

$$
|l_{j+1}-C_0l_j|\le(1+\pi/2)\gamma\le3\gamma .
$$

再次归纳，$|l_j-l_0 C_0^j|\le3j\gamma$。由 $\varphi(0)=1$、$\varphi(j)=\prod_{i=0}^{j-1}l_i$，两个单位因子乘积的差模至多各因子差模之和（望远镜展开），所以

$$
|\varphi(j)-l_0^j C_0^{j(j-1)/2}|
\le\frac32j(j-1)\gamma\qquad(0\le j\le p).
$$

由于 $p$ 奇，$p(p-1)/2$ 为 $p$ 的整数倍，且 $C_0^p=1,\varphi(p)=1$，取 $j=p$ 得 $|l_0^p-1|\le\frac32p(p-1)\gamma$。取 $l_0$ 最近的 $p$ 次单位根 $\lambda_\varphi$，仍使用起初根误差界，得

$$
|l_0-\lambda_\varphi|\le\frac{3\pi}{4}(p-1)\gamma\le3p\gamma.
$$

再用单位根乘积差，一次替换 $l_0^j$ 的误差至多 $3jp\gamma$。对整数 $0\le j<p$ 统一得到

$$
\boxed{|\varphi(j)-\lambda_\varphi^j C_0^{j(j-1)/2}|
\le 5p^2\gamma .}
$$

此处始终由具体有限周期约束推出根位置，不是仅因近似相位函数有限维而使用不带常数的紧性。

## 137.4 恢复正确的二维极值相位并估计全局距离

写 $C_0=\chi(2A)$（$2$ 在奇素域可逆），并分别取 $\lambda_g=\chi(A+B_1)$、$\lambda_h=\chi(A+B_2)$。则第3节的精确字符表达分别是 $\chi(Aj^2+B_1j)$、$\chi(Aj^2+B_2j)$。两方的二次系数相同。乘积恢复一个第135章的极值相位 $\chi(AQ(u)+b\cdot u)$（$b=(B_1,B_2)$）。由第2节分离误差和第3节两坐标的误差累加，

$$
\begin{aligned}
|\zeta(u)-\chi(AQ(u)+b\cdot u)|
&\le\varepsilon+10p^2\gamma\\
&\le101p^2\varepsilon=404p^{9/2}\sqrt\Delta .
\end{aligned}
$$

恢复 $f(0)/|f(0)|$ 的单位整体相位，便得到一个单位输入极值 $m$；概率范数中的误差由统一相位误差和原模误差控制，

$$
\|f-m\|_2\le p\sqrt\Delta+404p^{9/2}\sqrt\Delta
\le405p^{9/2}\sqrt\Delta .
$$

以上假设 $\Delta\le1/(16p^4)$。在其余情况，任意两个单位范数输入间距离不超过2，而 $512p^{9/2}\sqrt\Delta\ge128p^{5/2}>2$，故用同一个放大后的常数覆盖全部输入。于是有显式全局定量结论

$$
\boxed{d(f,\mathcal M)\le512p^{9/2}\sqrt{\mathfrak D(f)}
\quad(\|f\|_2=1).}
$$

等价地 $\mathfrak D(f)\ge d(f,\mathcal M)^2/(512^2 p^9)$。它当然不是最优的素数依赖；本章的目标是提供由有限方程纠错得到的实际全局下界，而不是猜测一个统一全局常数。

## 137.5 与统一局部谱隙衔接和适用范围

若单位范数输入的亏损进一步满足

$$
\mathfrak D(f)\le (2048)^{-2}p^{-9},
$$

则上节界保证 $d(f,\mathcal M)\le1/4$，恰进入第136章的统一局部稳定邻域。于是又有

$$
\tfrac14 d(f,\mathcal M)^2\le \mathfrak D(f)\le5d(f,\mathcal M)^2.
$$

特别在这个明确的亏损范围内，距离界可以从粗略的 $512p^{9/2}\sqrt\Delta$ 改为 $2\sqrt\Delta$，常数与素数无关。两级结论的逻辑不同：全局相位纠错保证进入局部区域，统一谱隙决定进入之后的精细距离。由于现在的全局界仍依赖素数，不能据此声称存在一个与 $p$ 无关的固定全局亏损阈值可强制所有输入进入该邻域。

本章和第136章均使用第135章非分裂情形的精确亏损分解及极值分类；分裂素域的碰撞零圆有不同大小，故不能把上述常数与分类无条件用于 $p\equiv1\pmod4$。最后对于非零任意输入，可以先除以 $\|f\|_2$ 规一化，亏损按四次齐次缩放后使用本章结论；零输入的原亏损为零，不需要确定相位。

## 习题

<div data-mb-exercise="ch137-ex01">

从碰撞纤维均方差恒等式和模亏损推出逐个合法相位乘积的误差界及其应用阈值。

</div>

<div data-mb-exercise="ch137-ex02">

用两个正交矩形族证明近似坐标分离以及两个坐标相位具有共同的近似二阶比值。

</div>

<div data-mb-exercise="ch137-ex03">

证明单位圆最近 $p$ 次根的误差界，并使用周期性将近似循环二阶方程纠正为精确二次字符，估算误差。

</div>

<div data-mb-exercise="ch137-ex04">

合成二维纠错相位，证明单位范数输入的显式全局稳定界，说明何以覆盖大亏损情况。

</div>

<div data-mb-exercise="ch137-ex05">

将全局量化稳定性与上一章统一局部谱隙结合，给保证进入局部邻域的亏损阈值。解释为何不是素数无关的全局稳定性证明。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十七章)
