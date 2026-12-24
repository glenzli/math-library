# 第五十一章　Jacobi 椭圆函数的加法与四分之一周期平移

三角函数的加法公式把两个角度的函数值组合成和角的函数值。Jacobi 椭圆函数虽然由反积分得到，但仍保留一个精确的加法法则，只是组合式中出现了依参数变化的分母。这里用上一章的三元自治微分系统和守恒关系证明实参数加法公式，再从四分之一周期读取一组特别简单的平移式。

## 51.1 加法公式的三个分子

固定 $0\le m<1$ 和实变量 $u,v$。记 $s,c,d$ 为 $u$ 处的三个 Jacobi 函数值，$a,b,e$ 为 $v$ 处对应值。由 [第五十章](50_jacobi_elliptic_amplitude_real_periods_and_limits.md)，

$$
s^2+c^2=a^2+b^2=1,\qquad d^2+ms^2=e^2+ma^2=1.
$$

置

$$
\begin{aligned}
\Delta&=1-ms^2a^2,\\
A&=sbe+acd,\\
B&=cb-sade,\\
C&=de-msacb.
\end{aligned}
$$

由于实参数范围内 $|s|,|a|\le1$，有 $\Delta\ge1-m>0$，所以 $A/\Delta,B/\Delta,C/\Delta$ 都在整个实轴上定义。它们将被证明恰是 $u+v$ 处的三个函数值。

## 51.2 先恢复守恒关系，再证明微分式

直接展开平方，交叉项恰好相消，得到

$$
A^2+B^2=(c^2+s^2e^2)(b^2+a^2d^2)=\Delta^2,
$$

以及

$$
C^2+mA^2=(d^2+ms^2b^2)(e^2+ma^2c^2)=\Delta^2.
$$

可见三元候选 $(\tilde s,\tilde c,\tilde d)=(A,B,C)/\Delta$ 保留两个守恒关系。由第二个关系及 $m<1$，$\tilde d^2\ge1-m>0$，且在 $u=0$ 时其值为 $e>0$，故在所有实 $u$ 都为正。

对 $u$ 求导时 $a,b,e$ 为常数。由已知微分系统，

$$
A'=cdbe-as(d^2+mc^2),\qquad
\Delta'=-2mscda^2.
$$

展开并使用 $d^2+ms^2=1$，得到

$$
\begin{aligned}
A'\Delta-A\Delta'
&=cdbe(1+ms^2a^2)\\
&\quad-as\big((d^2+mc^2)\Delta-2ma^2c^2d^2\big)\\
&=cdbe(1+ms^2a^2)-as(d^2e^2+mc^2b^2)=BC.
\end{aligned}
$$

其中第二个等号的括号恒等式可由 $s^2d^2+ms^2c^2+2c^2d^2=d^2+c^2$ 验证。因此 $\tilde s'=\tilde c\tilde d$。再对两个守恒式求导，由 $\tilde d>0$ 得 $\tilde d'=-m\tilde s\tilde c$；在 $\tilde c\ne0$ 处得 $\tilde c'=-\tilde s\tilde d$，并由连续性延到其零点。为说明最后一步，函数 $\tilde c$ 为实解析：原振幅函数由实解析函数局部反演而得，且分母不为零。它不恒为零，因为在 $u=0$ 时其值为 $b$，若 $b=0$ 则 $a=\pm1$，并有 $B'(0)=-ae\ne0$。

于是三个候选满足原自治微分方程；在 $u=0$ 时它们取值 $(a,b,e)$，与 $(\operatorname{sn}(u+v),\operatorname{cn}(u+v),\operatorname{dn}(u+v))$ 初值相同。由常微分方程解在公共定义区间上的唯一性，三条加法公式成立：

$$
\operatorname{sn}(u+v)=A/\Delta,\qquad
\operatorname{cn}(u+v)=B/\Delta,\qquad
\operatorname{dn}(u+v)=C/\Delta.
$$

我们只证明了实变量与给定参数范围下的公式；复变量时分母可能为零，延拓及极点问题需要另行处理。

## 51.3 四分之一周期的有理平移

取 $v=K(m)$，则 $a=1,b=0,e=k'=\sqrt{1-m}$，此时 $\Delta=1-ms^2=d^2$。代入加法公式，

$$
s(u+K)=\frac{c(u)}{d(u)},\qquad
c(u+K)=-\frac{k's(u)}{d(u)},\qquad
d(u+K)=\frac{k'}{d(u)}.
$$

应用两次便有 $s(u+2K)=-s(u)$、$c(u+2K)=-c(u)$ 和 $d(u+2K)=d(u)$，联系上一章从积分得到的半周期公式。对实轴且 $m<1$，$d(u)$ 有正下界，因此这里没有除零困难。

在 $m=0$ 时 $k'=d=1$、$K=\pi/2$。三个式子分别退化为熟悉的 $\sin(u+\pi/2)=\cos u$、$\cos(u+\pi/2)=-\sin u$ 及恒等式 $1=1$。当 $m\uparrow1$，$K(m)$ 趋无穷，此时不能把含 $u+K(m)$ 的移动点直接代入固定自变量的双曲极限。

## 51.4 二倍角与有理计算

在加法公式取 $v=u$，便得

$$
s(2u)=\frac{2scd}{1-ms^4},\qquad
c(2u)=\frac{c^2-s^2d^2}{1-ms^4},\qquad
d(2u)=\frac{d^2-ms^2c^2}{1-ms^4}.
$$

当 $m$ 固定在小于一的闭区间时，分母一致远离零。因而可以先计算较小自变量上的值，再利用二倍角得到较大自变量的值。不过这不是浮点误差不会被放大的证明；尤其在 $m$ 接近一且 $|s|$ 接近一时，$1-ms^4$ 可能很小，需要额外分析相对误差与舍入。守恒关系提供了简单的相容性检查，但守恒量成立的三元组仍有多个可能值，不能只靠它们验证所有计算结果。

## 51.5 习题

<div data-mb-exercise="ch51-ex01">

对 51.1 定义的分子，展开并验证 $A^2+B^2=\Delta^2$ 与 $C^2+mA^2=\Delta^2$。

</div>

<div data-mb-exercise="ch51-ex02">

独立计算 $A'$ 与 $\Delta'$，并验证 $A'\Delta-A\Delta'=BC$ 中用到的括号恒等式。

</div>

<div data-mb-exercise="ch51-ex03">

用两个守恒关系和 $\tilde s'=\tilde c\tilde d$ 得另两个导数关系；为什么要处理 $\tilde c=0$，而 $\tilde d$ 不会为零？

</div>

<div data-mb-exercise="ch51-ex04">

从加法公式推导四分之一周期平移式，再应用两次得到半周期关系。将 $m=0$ 代入核对三角函数。

</div>

<div data-mb-exercise="ch51-ex05">

取 $v=u$ 推导二倍角式。再设 $m=1/2$、$u$ 满足 $s(u)=1/\sqrt2$ 且 $c(u)>0$，算出 $s(2u),c(2u),d(2u)$ 的精确值并验证两个守恒关系。

</div>

[本章习题解答](SOLUTIONS.md#第五十一章)
