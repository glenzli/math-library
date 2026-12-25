# 第二百一十三章 正定矩阵对数的预解算子、导数与对数行列式灵敏度

第206章将对数行列式写成正定矩阵对数的迹，第211章又用积分研究了矩阵指数的 Fréchet 导数。矩阵对数的数值难点在于靠近奇异谱时的灵敏度。对于实对称正定矩阵，存在一种不必跟踪单独特征向量的预解算子积分公式，它不仅定义对数，还直接给出非交换扰动的导数、有限扰动误差界和对数行列式的曲率。

## 213.1 正定谱对数与预解算子积分

实对称正定矩阵 $A\in\mathbb R^{n\times n}$ 有正交谱分解 $A=U\operatorname{diag}(\lambda_i)U^T$。定义其对数为

$$
\log A=U\operatorname{diag}(\log\lambda_i)U^T.
$$

这一定义独立于同一特征值空间中的基选择。它是对称矩阵，满足 $e^{\log A}=A$，并且是满足该指数关系的唯一实对称矩阵：任一对称解本身可对角化，在每个特征值上标量指数一一对应于正数。这里仅讨论正定谱对数，不试图赋予任意实矩阵统一的实对数分支。

对于 $\lambda>0$，

$$
\log\lambda=\int_0^\infty\left(\frac1{1+t}-\frac1{\lambda+t}\right)dt.
$$

对有限上限直接积分、再令上限趋于无穷即可验证。标量被积函数在无穷远处是 $O(t^{-2})$，在0处也有限。用正交谱分解逐分量积分，得到矩阵表达式

$$
\log A=\int_0^\infty\left(\frac1{1+t}I-(A+tI)^{-1}\right)dt .
$$

由于矩阵维数有限，以上积分按谱范数绝对收敛，故适合用来研究小扰动下的差值关系。

## 213.2 有限扰动的非交换 Lipschitz 界

令 $A,B$ 都是实对称正定矩阵，且共同满足 $A\succeq mI$、$B\succeq mI$，其中 $m>0$。预解算子恒等式给

$$
(A+tI)^{-1}-(B+tI)^{-1}
=(A+tI)^{-1}(B-A)(B+tI)^{-1}.
$$

左乘 $A+tI$、右乘 $B+tI$ 就能直接核对恒等式，不要求两矩阵可交换。积分后可得

$$
\|\log B-\log A\|_2\le
\|B-A\|_2\int_0^\infty\frac{dt}{(m+t)^2}
=\frac{\|B-A\|_2}{m}.
$$

这条误差界只依赖共同的严格正下界。若用 $\lambda_{\min}(A)=a_0$ 与 $\|B-A\|_2\le\delta<a_0$，则对称矩阵 Rayleigh 商给 $B\succeq(a_0-\delta)I$，可取 $m=a_0-\delta$。没有正的谱下界时，不能给所有正定矩阵统一的全局 Lipschitz 常数，例如单变量正数 $A=\varepsilon,B=2\varepsilon$ 时，输入差趋于0，对数差却恒为 $\log2$。

## 213.3 一阶导数、二阶余项和正方向的保序性

设 $A$ 正定，定义 $R_A(t)=(A+tI)^{-1}$。对称方向 $E$ 的线性映射

$$
L_A^{\log}(E)=\int_0^\infty R_A(t)E R_A(t)\,dt
$$

绝对收敛，因为 $R_A$ 的范数不超过 $1/(\lambda_{\min}(A)+t)$。这恰是对数在正定锥内部的 Fréchet 导数。

**定理。** 若 $A$ 与 $A+E$ 均满足 $\succeq mI$、$m>0$，则

$$
\|\log(A+E)-\log A-L_A^{\log}(E)\|_2
\le\frac{\|E\|_2^2}{2m^2}.
$$

**证明。** 写 $B=A+E$，由预解恒等式 $R_A-R_B=R_A E R_B$，并把右侧中的 $R_B$ 用 $R_A-R_AER_B$ 代换，得到

$$
R_A-R_B=R_AER_A-R_AER_AER_B .
$$

所以减线性项后积分余项的范数不超过 $\|E\|_2^2\int_0^\infty(m+t)^{-3}dt=\|E\|_2^2/(2m^2)$。对于固定正定 $A$，所有充分小的对称扰动均有共同正下界 $m=\lambda_{\min}(A)/2$，因此余项是统一的二阶量，证明 Fréchet 可微性。证毕。

若 $E\succeq0$，则 $R_A(t)ER_A(t)\succeq0$，故导数映射保正。进一步，若 $B\succeq A\succ0$，沿线段 $A+s(B-A)$ 均处在正定锥内；由上述积分公式（预解算子依赖连续且有一致可积界）可知导数连续。沿线段积分正方向的导数，得到 $\log B\succeq\log A$。注意证明不是把两个不同基下的特征值逐一相减，而是利用全矩阵的正性结构。

设 $a_0=\lambda_{\min}(A)>0$。对单位对称扰动方向，导数范数不超过 $\int_0^\infty(a_0+t)^{-2}dt=1/a_0$。取一个对应最小特征值的单位特征向量 $v$，令 $E=vv^T$，则 $R_A(t)ER_A(t)=(a_0+t)^{-2}E$，恰好达到上界。因此相对于对称谱范数扰动，精确绝对条件数为 $1/a_0$。即便矩阵对数本身数值很小，绝对灵敏度也不会因此变小；若 $A=I$，真实对数为零，通常的输出相对误差无定义。

## 213.4 对数行列式的导数与二阶曲率

对实对称正定矩阵，$f(A)=\log\det A=\operatorname{tr}(\log A)$。由线性迹与上节导数交换，以及迹的循环性，

$$
\begin{aligned}
Df(A)[E]
&=\int_0^\infty\operatorname{tr}(R_A(t)ER_A(t))\,dt\\
&=\operatorname{tr}\left(E\int_0^\infty R_A(t)^2\,dt\right)
=\operatorname{tr}(A^{-1}E).
\end{aligned}
$$

最后一步由谱分解在每个特征值 $\lambda_i$ 上积分 $\int_0^\infty(\lambda_i+t)^{-2}dt=1/\lambda_i$。沿对称方向 $E$ 且矩阵 $A+sE$ 仍正定时，再对逆矩阵求导（微分恒等式 $(A+sE)(A+sE)^{-1}=I$），有

$$
\frac{d^2}{ds^2}f(A+sE)
=-\operatorname{tr}\bigl((A+sE)^{-1}E(A+sE)^{-1}E\bigr)\le0 .
$$

因为将迹循环重排后，负号以内是对称矩阵 $(A+sE)^{-1/2}E(A+sE)^{-1/2}$ 的平方迹，也就是其 Frobenius 范数平方。这证明对数行列式在正定锥上为凹函数，方向 $E\ne0$ 时严格负。

若线段全体 $\succeq mI$，则二阶导数绝对值不超过 $\|E\|_F^2/m^2$。标量二阶余项积分给出

$$
-\frac{\|E\|_F^2}{2m^2}
\le f(A+E)-f(A)-\operatorname{tr}(A^{-1}E)\le0 .
$$

因此即使整体矩阵对数的估计还未算出，也可通过适当认证的逆矩阵作用和 Frobenius 范数给出对数行列式有限扰动的一阶偏差证书。

## 习题

<div data-mb-exercise="ch213-ex01">

已知 $\lambda_{\min}(A)\ge2$、对称扰动 $\|E\|_2\le0.1$。证明 $B=A+E$ 正定，并分别求矩阵对数的有限差值上界和减去线性项后的二阶余项上界。

</div>

<div data-mb-exercise="ch213-ex02">

取 $A=\operatorname{diag}(1,4)$、$E=\begin{pmatrix}0&1\\1&0\end{pmatrix}$，直接计算预解算子积分给出的 $L_A^{\log}(E)$，比较 $A^{-1}E$，并说明哪一个是正确的矩阵对数方向导数。

</div>

<div data-mb-exercise="ch213-ex03">

取 $A=\operatorname{diag}(1/4,3,5)$。求谱范数对称扰动下矩阵对数的绝对条件数，并给一个达到它的正半定单位方向。说明若把最小特征值进一步放小，条件数怎样改变。

</div>

<div data-mb-exercise="ch213-ex04">

设 $A=\operatorname{diag}(2,3)$、$E=\operatorname{diag}(0.1,-0.1)$。计算 $\operatorname{tr}(A^{-1}E)$ 与真实对数行列式的变化，并用共同的正下界 $m=2$ 给出一阶余项区间。

</div>

<div data-mb-exercise="ch213-ex05">

设 $A,B$ 实对称正定，$B-A\succeq0$。用预解算子保序（或对数导数积分）证明 $\log B-\log A\succeq0$。再解释为什么单独比较 $A$、$B$ 的排序特征值不能证明这一矩阵不等式。

</div>

[本章习题解答](SOLUTIONS.md#第二百一十三章)
