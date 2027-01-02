# 第六十六章　线性方程的扰动与残差：一个近似解究竟离真解多远

上一章研究右端扰动的相对误差界。进一步考虑系数矩阵扰动，并在矩阵与右端固定时研究近似解的残差和前向误差。本章给出逆矩阵扰动估计与同时扰动的非渐近上界，再说明残差、前向误差与后向误差之间的区别。所有结论在精确算术下成立，不对特定浮点求解算法作稳定性假设。

## 66.1 小矩阵扰动与逆的 Neumann 级数

固定同阶实方阵或复方阵，使用诱导二范数 $\|\cdot\|_2$。对任意同阶方阵 $F$，若 $\|F\|_2<1$，则 $I+F$ 可逆，且
$$
(I+F)^{-1}=\sum_{j=0}^{\infty}(-F)^j,\qquad
\|(I+F)^{-1}\|_2\le\frac1{1-\|F\|_2}.
\tag{66.1}
$$
由范数的次乘性可证：该矩阵级数在范数意义下由收敛几何级数控制，故在有限维矩阵空间中收敛。其部分和 $S_N=\sum_{j=0}^N(-F)^j$ 满足 $(I+F)S_N=S_N(I+F)=I-(-F)^{N+1}$，余项范数趋于零，故极限是双侧逆。对级数应用三角不等式即得范数界。

**定理 66.1（逆矩阵的扰动界）。** 设 $A$ 可逆，$E$ 为同阶扰动矩阵。若
$$
\theta=\|A^{-1}E\|_2<1,
$$
则 $A+E$ 可逆，且
$$
\begin{aligned}
\|(A+E)^{-1}\|_2&\le\frac{\|A^{-1}\|_2}{1-\theta},\\
\|(A+E)^{-1}-A^{-1}\|_2
&\le\frac{\theta}{1-\theta}\|A^{-1}\|_2 .
\end{aligned}
$$

**证明。** 写 $A+E=A(I+A^{-1}E)$。由于 $\|A^{-1}E\|_2=\theta<1$，由 (66.1)，后一因子可逆；所以
$$
(A+E)^{-1}=(I+A^{-1}E)^{-1}A^{-1}.
$$
由次乘性及 (66.1) 得第一式。再利用恒等式
$$
(I+A^{-1}E)^{-1}-I=-(I+A^{-1}E)^{-1}A^{-1}E,
$$
得
$$
(A+E)^{-1}-A^{-1}=-(I+A^{-1}E)^{-1}A^{-1}E A^{-1}.
$$
取范数并代入界即得第二式。$\square$

令 $\varepsilon_A=\|E\|_2/\|A\|_2$，则 $\theta\le\|A^{-1}\|_2\|E\|_2=\kappa_2(A)\varepsilon_A$。因此特别地，当 $\kappa_2(A)\varepsilon_A<1$ 时，扰动后的矩阵可逆，并有相对逆矩阵误差界
$$
\frac{\|(A+E)^{-1}-A^{-1}\|_2}{\|A^{-1}\|_2}
\le\frac{\kappa_2(A)\varepsilon_A}{1-\kappa_2(A)\varepsilon_A}.
$$
这个充分条件与上一章的最近奇异距离一致；若不满足严格阈值，则不能由该充分条件推出可逆性，但矩阵未必奇异。

## 66.2 系数和右端同时变化时的解误差

令 $A$ 可逆、$b\ne0$，记 $x=A^{-1}b$。考虑扰动后的方程
$$
(A+E)(x+\delta x)=b+\delta b,
$$
其中 $E,\delta b$ 为给定扰动。

**定理 66.2（同时扰动的相对解误差）。** 若 $\kappa_2(A)\varepsilon_A<1$，其中 $\varepsilon_A=\|E\|_2/\|A\|_2$，并记 $\varepsilon_b=\|\delta b\|_2/\|b\|_2$，则扰动后的方程有唯一解，且
$$
\frac{\|\delta x\|_2}{\|x\|_2}
\le
\frac{\kappa_2(A)}{1-\kappa_2(A)\varepsilon_A}
(\varepsilon_A+\varepsilon_b).
\tag{66.2}
$$
更精确的绝对误差界为
$$
\|\delta x\|_2\le
\frac{\|A^{-1}\|_2}{1-\|A^{-1}E\|_2}
\bigl(\|\delta b\|_2+\|E\|_2\|x\|_2\bigr).
$$

**证明。** 由定理 66.1，扰动后的矩阵可逆，故存在唯一解。将扰动后的方程展开后减去原方程 $Ax=b$，得
$$
(A+E)\delta x=\delta b-Ex.
$$
于是
$$
\|\delta x\|_2
\le\|(A+E)^{-1}\|_2(\|\delta b\|_2+\|E\|_2\|x\|_2).
$$
由逆矩阵范数的第一式可得绝对误差界。因为 $b\ne0$ 且 $A$ 可逆，$x\ne0$；可除以 $\|x\|_2$。利用 $\|b\|_2\le\|A\|_2\|x\|_2$，有
$$
\frac{\|\delta b\|_2}{\|x\|_2}\le\|A\|_2\varepsilon_b,
\qquad
\|E\|_2=\|A\|_2\varepsilon_A.
$$
再用 $\|A^{-1}E\|_2\le\kappa_2(A)\varepsilon_A$ 代替分母中的量，得 (66.2)。$\square$

当 $E=0$，所得上界为上一章的右端相对误差界。当 $\delta b=0$，所得估计仅涉及系数矩阵扰动，分母中的量刻画接近奇异边界时可能发生的误差放大。上述估计在指定阈值内严格成立，并非仅保留一阶项的渐近近似。

## 66.3 残差、前向误差以及双向界

考虑系数矩阵与右端均固定的线性方程 $Ax=b$，其中 $A$ 可逆且 $b\ne0$。给定任意近似解 $\widehat x$，定义残差为
$$
r=b-A\widehat x.
$$
精确解为 $x=A^{-1}b$，定义误差 $e=x-\widehat x$。二者满足 $r=Ae$，因而 $e=A^{-1}r$，该等式与近似解的计算方法无关。

**定理 66.3（相对残差与相对前向误差）。** 设
$$
\rho=\frac{\|r\|_2}{\|b\|_2},\qquad
\eta=\frac{\|x-\widehat x\|_2}{\|x\|_2}.
$$
则
$$
\frac{\rho}{\kappa_2(A)}
\le\eta\le\kappa_2(A)\rho.
\tag{66.3}
$$

**证明。** 因 $e=A^{-1}r$，有 $\|e\|_2\le\|A^{-1}\|_2\|r\|_2$，并且 $\|b\|_2\le\|A\|_2\|x\|_2$。结合两式得到上界
$$
\eta\le\|A^{-1}\|_2\rho\frac{\|b\|_2}{\|x\|_2}\le\kappa_2(A)\rho.
$$
另一方面 $\|r\|_2\le\|A\|_2\|e\|_2$，而 $\|x\|_2\le\|A^{-1}\|_2\|b\|_2$，故
$$
\rho\le\|A\|_2\eta\frac{\|x\|_2}{\|b\|_2}\le\kappa_2(A)\eta.
$$
移项得到下界。$\square$

**例 66.4（小残差并不自动意味着小前向误差）。** 取 $A=\operatorname{diag}(1,\varepsilon)$，$0<\varepsilon<1$，$b=(1,0)^\mathsf T$。精确解为 $x=(1,0)^\mathsf T$，给定近似解 $\widehat x=(1,1)^\mathsf T$，则
$$
r=(0,-\varepsilon)^\mathsf T,\qquad
x-\widehat x=(0,-1)^\mathsf T.
$$
相对残差为 $\varepsilon$，趋于零时，相对前向误差仍为一。这与 (66.3) 一致，因为 $\kappa_2(A)=1/\varepsilon$，相对前向误差达到上界。因此，仅凭残差信息，小残差不能保证小前向误差。

## 66.4 只扰动矩阵时的最小后向误差

前向误差度量近似解与原问题精确解的差异；后向误差度量使近似解成为扰动后问题精确解所需的最小扰动。本节限定右端 $b$ 不变，仅允许扰动矩阵 $A$。

固定 $\widehat x\ne0$，定义矩阵绝对后向误差
$$
\beta_A=\inf\{\|E\|_2:(A+E)\widehat x=b\}.
$$
如前记残差 $r=b-A\widehat x$，则约束等价于 $E\widehat x=r$。此模型只要求扰动后的方程有解 $\widehat x$，没有额外要求矩阵 $A+E$ 可逆；若另加可逆性约束，必须重新检验构造的扰动是否满足。

**定理 66.5（矩阵后向误差的精确值）。** 对任意 $\widehat x\ne0$，有
$$
\beta_A=\frac{\|r\|_2}{\|\widehat x\|_2}.
$$
而且可由矩阵
$$
E_*=\frac{r\widehat x^*}{\|\widehat x\|_2^2}
$$
达到。若 $r\ne0$ 则 $E_*$ 秩一，若 $r=0$ 则它为零矩阵。

**证明。** 对任意满足约束的 $E$，有 $\|r\|_2=\|E\widehat x\|_2\le\|E\|_2\|\widehat x\|_2$，故 $\|E\|_2\ge\|r\|_2/\|\widehat x\|_2$。另一方面，所构造的 $E_*$ 满足
$$
E_*\widehat x=r\frac{\widehat x^*\widehat x}{\|\widehat x\|_2^2}=r,
$$
故满足约束。对任意向量 $v$，利用 Cauchy–Schwarz 可得
$$
\|E_*v\|_2
=\frac{\|r\|_2|\widehat x^*v|}{\|\widehat x\|_2^2}
\le\frac{\|r\|_2}{\|\widehat x\|_2}\|v\|_2.
$$
取单位向量 $v=\widehat x/\|\widehat x\|_2$ 时等号成立，故该 $E_*$ 的范数等于下界。$\square$

如果 $\widehat x=0$ 且 $b\ne0$，则任何 $E$ 都不能使 $(A+E)\widehat x=b$，所以矩阵后向误差的相应可行集合为空；此时公式不适用。若 $b=0$ 且 $\widehat x=0$，无需扰动即为精确解，误差为零。

仅允许扰动右端时则不同：使 $A\widehat x=b+\delta b$ 的唯一右端扰动为 $\delta b=-r$，其绝对范数恰为 $\|r\|_2$；在 $b\ne0$ 时，相对右端后向误差就是 $\rho$。若 $b=0$，则不能以 $\|b\|_2$ 作相对归一化。因此，后向误差必须明确相应的扰动模型：仅系数矩阵、仅右端或同时扰动二者。

如果 $A$ 可逆，则将 $\beta_A$ 除以 $\|A\|_2$ 得矩阵相对后向误差。小矩阵相对后向误差表明近似解是某个邻近矩阵问题的精确解；前向误差仍须结合条件数和扰动估计判定。具体地，若 $A$ 可逆、$b\ne0$、$\widehat x\ne0$，令 $\varepsilon_A=\beta_A/\|A\|_2$。若 $\kappa_2(A)\varepsilon_A<1$，则最小扰动 $E_*$ 满足定理 66.1 的可逆条件，$\widehat x$ 是 $(A+E_*)\widehat x=b$ 的唯一解。定理 66.2 取 $\delta b=0$，给出 $\|x-\widehat x\|_2/\|x\|_2\le \kappa_2(A)\varepsilon_A/(1-\kappa_2(A)\varepsilon_A)$。因此在该定量条件下，矩阵后向误差可以控制前向误差。因此须区分条件数与残差。

## 习题

<div data-mb-exercise="ch66-ex01">

**66.1** 令 $A=\operatorname{diag}(2,1)$、$E=\operatorname{diag}(0,-1/4)$。求 $\|A^{-1}E\|_2$、两个逆矩阵及逆矩阵差的范数，验证定理 66.1 的两个上界。

</div>

<div data-mb-exercise="ch66-ex02">

**66.2** 取 $A=\operatorname{diag}(2,1)$、$b=(2,1)^\mathsf T$、$E=\operatorname{diag}(0,1/10)$、$\delta b=(0,1/5)^\mathsf T$。求新旧解、相对误差及式 (66.2) 的上界。

</div>

<div data-mb-exercise="ch66-ex03">

**66.3** 对 $A=\operatorname{diag}(1,1/100)$、$b=(1,0)^\mathsf T$，给定近似解 $\widehat x=(1,2)^\mathsf T$。计算相对残差与相对前向误差，核对式 (66.3) 两侧并指出哪侧取等。

</div>

<div data-mb-exercise="ch66-ex04">

**66.4** 设 $A=I_2,\ b=(2,1)^\mathsf T,\ \widehat x=(1,1)^\mathsf T$。求只改变矩阵时的最小绝对后向误差与达到它的具体扰动，并验证扰动后的方程确实成立。

</div>

<div data-mb-exercise="ch66-ex05">

**66.5** 取 $A=\operatorname{diag}(1,1/10)$、$b=(1,0)^\mathsf T$ 与 $\widehat x=(1,1)^\mathsf T$。分别求矩阵相对后向误差、右端相对后向误差与相对前向误差，说明三种误差的区别。

</div>
