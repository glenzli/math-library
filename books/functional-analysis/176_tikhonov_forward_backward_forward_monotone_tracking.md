# 第一百七十六章 一般单调 Lipschitz 和算子的锚定前向后向前向跟踪

上一章使用余强单调性控制一次前向步。但在反对称线性映射、鞍点型单调系统等情形中，单调 Lipschitz 映射不一定余强单调，前向映射可能扩大距离。本章引入前向后向前向（forward-backward-forward）校正，并利用隐式锚定项的强单调性，从平方距离账本中提取固定正则化强度的收缩。这将记忆中的移动目标跟踪方法推广到一般单调 Lipschitz 和算子。

## 176.1 正则化校正方案

设 $A:H\rightrightarrows H$ 极大单调，$B:H\to H$ 单调且 $L$-Lipschitz，$L>0$（若 $B$ 为常映射，也可任选正 Lipschitz 上界）。上一章第1节的收缩证明仍适用，故 $M=A+B$ 极大单调。假设 $Z=\operatorname{zer}(A+B)$ 非空，锚点 $a\in H$，最近点 $z_*=P_Za$。对 $\varepsilon>0$，静态点 $z=z_\varepsilon$ 满足 $0\in A z+Bz+\varepsilon(z-a)$。

给定 $0<\tau<1/L$，先作隐式锚定前向后向步

$$
y=J_{\frac{\tau}{1+\tau\varepsilon}A}
\left(\frac{x-\tau Bx+\tau\varepsilon a}{1+\tau\varepsilon}\right),
$$

再作前向校正

$$
\boxed{x^+=F_{\tau,\varepsilon}x=y-\tau(By-Bx).}
$$

第一步等价于 $(x-y)/\tau-Bx-\varepsilon(y-a)\in Ay$。若 $x=z_\varepsilon$，第一步有 $y=z_\varepsilon$，第二步校正为零，所以 $z_\varepsilon$ 是该映射的不动点。需要强调的是 $y\in\operatorname{dom}A$，但 $x^+$ 未必在 $\operatorname{dom}A$ 中；因 $B$ 定义在全 Hilbert 空间，下一步仍有意义。如果 $A=N_C$，每次第一步的投影点 $y$ 可行，而校正点 $x^+$ 不一定可行，不能将该方法误称为所有实际迭代点均可行的投影梯度。

## 176.2 一步平方距离的严格下降

令 $A_\varepsilon=A+\varepsilon(I-a)$，即 $A_\varepsilon y=Ay+\varepsilon(y-a)$。它是 $\varepsilon$-强单调算子：任意两个图点之差内积至少 $\varepsilon$ 乘位移范数平方。第一步与静态零点关系分别给

$$
(x-y)/\tau-Bx\in A_\varepsilon y,\qquad -Bz\in A_\varepsilon z .
$$

因此

$$
\langle x-y,y-z\rangle
\ge \tau\langle Bx-Bz,y-z\rangle+\tau\varepsilon\|y-z\|^2 .
$$

利用 $B$ 的单调性 $\langle By-Bz,y-z\rangle\ge0$，可将右边第一项进一步下界为 $\tau\langle Bx-By,y-z\rangle$。由校正式展开范数平方，

$$
\begin{aligned}
\|x^+-z\|^2
&=\|y-z\|^2+2\tau\langle Bx-By,y-z\rangle
+\tau^2\|Bx-By\|^2\\
&\le\|y-z\|^2+2\langle x-y,y-z\rangle
-2\tau\varepsilon\|y-z\|^2+\tau^2 L^2\|x-y\|^2.
\end{aligned}
$$

前两项结合为 $\|x-z\|^2-\|x-y\|^2$，于是得到

$$
\boxed{\|x^+-z\|^2\le\|x-z\|^2
-(1-\tau^2L^2)\|x-y\|^2-2\tau\varepsilon\|y-z\|^2.}
$$

这里两个负项作用不同：第一项是修正前向误差后的普通 Fejér 型下降；第二项来自锚定强单调性，负责完整的零点选择。两项皆为严格正系数，因这是固定 $\varepsilon>0$ 且 $\tau L<1$ 的情形。

## 176.3 从双项下降提取单目标收缩因子

对任意两个向量 $r,v$ 与正数 $c,d$，有

$$
c\|r\|^2+d\|v\|^2\ge\frac{cd}{c+d}\|r+v\|^2.
$$

证明是将左边减右边后写成 $\|cr-dv\|^2/(c+d)$。应用于 $r=x-y,v=y-z$，取 $c=1-\tau^2L^2>0$、$d=2\tau\varepsilon>0$。定义

$$
m(\tau,\varepsilon)=\frac{(1-\tau^2L^2)(2\tau\varepsilon)}
{1-\tau^2L^2+2\tau\varepsilon},\qquad
q(\tau,\varepsilon)=\sqrt{1-m(\tau,\varepsilon)}.
$$

由于 $0<m<c\le1$，有 $0<q<1$。于是第2节得

$$
\boxed{\|F_{\tau,\varepsilon}x-z_\varepsilon\|\le
q(\tau,\varepsilon)\|x-z_\varepsilon\|.}
$$

这已经足以使固定正则目标的算法从任意初值线性收敛，也给不动点唯一性（若 $F_{\tau,\varepsilon}x=x$，则上述式迫使 $x=z_\varepsilon$）。但注意它是**相对于已知静态点的距离收缩**，这里并未证明任意两点间的全局 Lipschitz 常数小于1，也不需要后者。该区别在一般单调 Lipschitz 的校正映射中很重要。

## 176.4 图方程误差与动态跟踪

在第 $k$ 步，允许第一步得到近似 $\widehat y_k$ 及其图元素 $\widehat w_k\in A\widehat y_k$，满足

$$
r_k=\widehat w_k+Bx_k+\varepsilon_k(\widehat y_k-a)
+(\widehat y_k-x_k)/\tau_k,\qquad \|r_k\|\le\rho_k,
$$

然后精确计算校正 $x_{k+1}=\widehat y_k-\tau_k(B\widehat y_k-Bx_k)$。若 $y_k$ 是第一步精确结果，由第175章同一单调性残差证明 $\|\widehat y_k-y_k\|\le \tau_k\rho_k/(1+\tau_k\varepsilon_k)$，这个证明不依赖 $B$ 余强单调，因为两残差中的 $Bx_k$ 相消。最终校正与准确校正之差满足

$$
\|x_{k+1}-F_{\tau_k,\varepsilon_k}x_k\|
\le\frac{(1+\tau_k L)\tau_k}{1+\tau_k\varepsilon_k}\rho_k.
$$

由于单次校正只需上一行中的 Lipschitz 差界，若它本身另有计算残差，可另将最终位置误差加入上述右端。

设 $e_k=\|x_k-z_{\varepsilon_k}\|$、$q_k=q(\tau_k,\varepsilon_k)$、$D=\|P_Za-a\|$。用第173章的静态路径漂移和第3节单目标收缩，得到

$$
e_{k+1}\le q_ke_k+
D\frac{|\varepsilon_{k+1}-\varepsilon_k|}
{\max(\varepsilon_{k+1},\varepsilon_k)}
+\frac{(1+\tau_k L)\tau_k}{1+\tau_k\varepsilon_k}\rho_k.
$$

如果 $\varepsilon_k\to0$、$\sum(1-q_k)=\infty$，并且两个扰动之和除以 $1-q_k$ 趋0，则第174章的标量跟踪引理给 $e_k\to0$，所以 $x_k\to P_Za$ 强收敛。

一个方便的充分条件是固定 $0<\tau_{\min}\le\tau_k\le\tau_{\max}<1/L$，并令 $\varepsilon_k=\varepsilon_0(k+1)^{-r}$、$0<r<1$。此时令 $c_0=1-\tau_{\max}^2L^2>0$，从

$$
1-q_k=\frac{m(\tau_k,\varepsilon_k)}{1+\sqrt{1-m(\tau_k,\varepsilon_k)}}
\ge\frac{c_0\tau_{\min}\varepsilon_k}{1+2\tau_{\max}\varepsilon_0}
$$

知累计收缩发散。漂移 $O((k+1)^{-1})$ 与其之比趋0，校正残差项至多常数乘 $\rho_k$，故 $\rho_k=o(\varepsilon_k)$ 足以保证强选择。若进一步 $\rho_k=O((k+1)^{-1})$，第174章递推给 $e_k=O((k+1)^{r-1})$，结合第173章局部误差界，与上一章相同地得静态误差与动态误差合成率。这仍只需与静态目的点的收缩，而不需要对整个校正映射作两点收缩证明。

第一步实际点 $\widehat y_k$ 也强趋 $z_*$：对精确 $y_k$，第2节下降给 $2\tau_k\varepsilon_k\|y_k-z_{\varepsilon_k}\|^2$ 的估计虽可能因 $\varepsilon_k\downarrow0$ 退化，但只需直接使用第一步预解非扩张性。其输入与 $z_{\varepsilon_k}$ 对应输入的差模至多 $(1+\tau_k L)\|x_k-z_{\varepsilon_k}\|/(1+\tau_k\varepsilon_k)$，故 $\|y_k-z_{\varepsilon_k}\|\le (1+\tau_{\max}L)e_k\to0$。再用第一步残差界知 $\widehat y_k-y_k\to0$。因此在 $A=N_C$ 的场景中，可行的第一步点也有同一强选择，无须假设最终校正点可行。

## 176.5 反对称旋转例子

取 $H=\mathbb R^2$，$A=0$（零算子），$B=LJ$，其中

$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
$$

因为 $J$ 反对称，$\langle Bx-By,x-y\rangle=0$，所以 $B$ 单调且 $L$-Lipschitz；但只要 $x\ne y$，$\|Bx-By\|^2>0$，不具备任何正的余强单调常数。取锚点 $a=0$，零点及各正则点均为0。若只做上一章的锚定前向后向一步，公式变成 $(I-\tau B)x/(1+\tau\varepsilon)$，距离倍率为

$$
\frac{\sqrt{1+\tau^2L^2}}{1+\tau\varepsilon}.
$$

对固定正 $\tau$ 和充分小 $\varepsilon$，此倍率大于1。若无正则项（取 $\varepsilon=0$ 作为算例），前向后向前向校正严格为

$$
x^+=(I-\tau B)x+\tau Bx-\tau B(I-\tau B)x
=(I-\tau B+\tau^2B^2)x.
$$

由 $B^2=-L^2I$，有 $\|x^+\|^2=(1-\tau^2 L^2+\tau^4 L^4)\|x\|^2$，在 $0<\tau L<1$ 时严格缩小。它直观展示了第二次前向校正怎样抑制单调但旋转的部分。对非零 $\varepsilon$ 的一般非线性算子，本章使用的是前述平方距离证明，而非假设算子可以同时对角化。

## 习题

<div data-mb-exercise="ch176-ex01">

推导锚定前向后向前向的两步公式，验证其静态不动点，并讨论箱投影等法锥模型下第一步和校正点的可行性区别。

</div>

<div data-mb-exercise="ch176-ex02">

从强单调性和 Lipschitz 单调前向算子证明两项平方下降，推导相对静态点的收缩因子。

</div>

<div data-mb-exercise="ch176-ex03">

证明不精确第一步的图方程残差经校正后的误差界，并建立移动目标递推。

</div>

<div data-mb-exercise="ch176-ex04">

对有上下界步长、多项式正则化日程证明收缩累计和扰动比例的条件，以及第一步点的强选择和量化误差。

</div>

<div data-mb-exercise="ch176-ex05">

计算反对称线性旋转例子中单次前向更新和无正则校正的距离倍率，解释余强单调假设的必要作用。

</div>

[本章习题解答](SOLUTIONS.md#第一百七十六章)
