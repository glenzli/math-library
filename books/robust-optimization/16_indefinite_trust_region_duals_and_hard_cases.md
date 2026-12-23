# 第十六章　球内的不定二次式，什么时候不能照着逆矩阵算

一个二次式在若干方向向下弯，放在整个空间上可能没有最小值，放进球里却一定有。看似只需提高对角线，直到二次项变成半正定，再解一个线性方程；但正好补到最低特征值等于零时，线性方程不会告诉你该沿哪个零方向走到球面。这里把两种情况分清，最后得到一个每个最优点都能检查的对偶证书。

## 16.1 一个足以判全局最优的等式

给实对称阵 $A$、向量 $b$、常数 $c$，考察
$$
p(r)=\min_{\|x\|_2\le r} q(x),\qquad q(x)=x^{\mathsf T}Ax+2b^{\mathsf T}x+c,\qquad r>0.
\tag{16.1}
$$
不假定 $A$ 半正定。固定 $\lambda\ge0$，记 $M_\lambda=A+\lambda I$。

**命题 16.1（带互补的半正定证书）。** 若 $x_\star$ 可行，且
$$
M_\lambda\succeq0,\qquad M_\lambda x_\star=-b,\qquad
\lambda(\|x_\star\|_2^2-r^2)=0 ,
\tag{16.2}
$$
则 $x_\star$ 是全局最优点。对同一 $\lambda$，其他所有最优点也满足式（16.2）。

**证明。** 由中心点处的线性方程展开，有
$$
q(x)-q(x_\star)
=(x-x_\star)^{\mathsf T}M_\lambda(x-x_\star)
 +\lambda\bigl(\|x_\star\|_2^2-\|x\|_2^2\bigr).
\tag{16.3}
$$
第一项非负；第二项在 $\lambda=0$ 时为零，否则 $\|x_\star\|_2=r$ 而 $x$ 可行，也非负。若 $x$ 同为最优，两项都必须为零。因 $M_\lambda$ 半正定，第一项为零等价于 $x-x_\star\in\ker M_\lambda$，故 $M_\lambda x=-b$；第二项为零则给 $x$ 的互补关系。反过来，任何满足同一证书的可行点都全局最优。

只满足平稳方程不能替代 $M_\lambda\succeq0$；正是半正定性把一个局部的导数等式变成了可对全球使用的不等式。

## 16.2 乘子在什么位置停下

**定理 16.2（乘子总能找到，包括最低特征方向）。** 对式（16.1）存在满足式（16.2）的点与乘子。令 $\lambda_0=\max(0,-\lambda_{\min}(A))$。对 $\lambda>\lambda_0$，定义
$$
x_\lambda=-(A+\lambda I)^{-1}b .
$$
若 $\ell=\lim_{\lambda\downarrow\lambda_0}\|x_\lambda\|_2>r$，则在 $\lambda>\lambda_0$ 存在唯一的 $\lambda$ 使 $\|x_\lambda\|_2=r$，并且 $x_\lambda$ 是唯一最优点。若 $\ell\le r$，可取 $\lambda=\lambda_0$，先求 $x_0=-M_{\lambda_0}^{\dagger}b$。当 $\lambda_0=0$ 时直接取 $x_0$；当 $\lambda_0>0$ 时向 $x_0$ 加入任一核向量 $v$，使 $\|v\|_2^2=r^2-\|x_0\|_2^2$。

**证明。** 将 $A$ 在一组正交特征基下对角化，特征值为 $\alpha_i$，$b_i$ 为 $b$ 在相应方向的分量。则
$$
\|x_\lambda\|_2^2=\sum_i\frac{b_i^2}{(\alpha_i+\lambda)^2}\qquad (\lambda>\lambda_0).
\tag{16.4}
$$
所有分母为正。右侧连续、在 $\lambda\to\infty$ 时趋零，且当 $b\ne0$ 时严格递减。若 $\ell>r$，就不可能 $b=0$，所以存在唯一正的边界乘子 $\lambda>\lambda_0$。它给出可行的平稳点、互补关系及正定 $M_\lambda$，由式（16.3）得唯一最优。

若 $\ell\le r$，在 $\alpha_i+\lambda_0=0$ 的方向上必有 $b_i=0$，否则式（16.4）在该端点发散。故 $b$ 落在 $M_{\lambda_0}$ 的值域，伪逆只在非零特征方向上取倒数，$x_0$ 是正交于核的解，且范数正是 $\ell$。当 $\lambda_0=0$，可行性和式（16.2）已经成立。若 $\lambda_0>0$，则最低特征值方向构成非零核，可以选所述长度的 $v$；正交性使 $x_0+v$ 恰在球面，且平稳方程不变。因此证书在所有情形成立。这也涵盖 $b=0$、伪逆解刚好在球面、或 $A$ 半正定但奇异等边界情形。

当最优乘子落在非零谱阈值 $\lambda_0$、必须朝零曲率方向补足半径时，常称为**硬情形**。不能在奇异方程里随便选最小范数解后就结束。例如 $A=\operatorname{diag}(-2,1)$、$b=(0,-1)^{\mathsf T}$、$r=1$，在阈值 $2$ 上最小范数解是 $(0,1/3)^{\mathsf T}$；它还没用满半径，真正最优的是在第一个坐标上补长 $\sqrt{8/9}$。关于计算信赖域步，见 [Moré–Sorensen 1983](https://doi.org/10.1137/0904038)。

## 16.3 下界为什么恰好取到最优值

乘子给球外无约束的二次式
$$
d_r(\lambda)=\inf_x \bigl\{q(x)+\lambda(\|x\|_2^2-r^2)\bigr\},\qquad \lambda\ge0 .
$$
对可行点，括号式不超过 $q(x)$，故 $d_r(\lambda)$ 是 $p(r)$ 的下界。

**定理 16.3（信赖域子问题的精确对偶）。** 有
$$
d_r(\lambda)=
\begin{cases}
c-\lambda r^2-b^{\mathsf T}M_\lambda^\dagger b,
  &M_\lambda\succeq0,\ b\in\operatorname{ran} M_\lambda,\\
-\infty,&\text{其他情形}.
\end{cases}
\qquad
p(r)=\max_{\lambda\ge0}d_r(\lambda).
\tag{16.5}
$$

**证明。** 若 $M_\lambda$ 有负特征值，沿对应方向放大 $x$，负的平方项压过线性项，下确界为 $-\infty$。若 $M_\lambda$ 半正定但 $b$ 有非零核分量，沿该核方向取合适符号放大，线性项趋于 $-\infty$。其余情形设 $x_\lambda^0=-M_\lambda^\dagger b$，配平方得到
$$
q(x)+\lambda(\|x\|_2^2-r^2)
=(x-x_\lambda^0)^{\mathsf T}M_\lambda(x-x_\lambda^0)
+c-\lambda r^2-b^{\mathsf T}M_\lambda^\dagger b .
$$
这给有限情形的下确界。定理 16.2 找到了一个满足平稳和互补的点：它是该无约束二次式的极小点，且附加的乘子项恰为零。因此这个乘子的下界等于 $q(x_\star)=p(r)$。不需要假定 $q$ 是凸函数。

## 习题

<div data-mb-exercise="ch16-ex01">

**练习 16.1。** 取 $A=\operatorname{diag}(2,1),\ b=(-1,0)^{\mathsf T},\ c=3,\ r=1$。求最优点及匹配的乘子和最优值。

</div>

<div data-mb-exercise="ch16-ex02">

**练习 16.2。** 对 $A=\operatorname{diag}(-2,1),\ b=(0,-1)^{\mathsf T},\ c=0,\ r=1$，求所有最优点及对偶最优值。说明伪逆点为什么不能充任原问题的最优点。

</div>

<div data-mb-exercise="ch16-ex03">

**练习 16.3。** 取 $A=\operatorname{diag}(-1,2),\ b=(-3,0)^{\mathsf T},\ c=0,\ r=1$。用式（16.4）求乘子。为什么不能一律将乘子取成 $\lambda_0$？

</div>

<div data-mb-exercise="ch16-ex04">

**练习 16.4。** 在 $b=0$ 的情况下，按最低特征值为正、为零、为负，分别描述全部最优点和最优值。

</div>

<div data-mb-exercise="ch16-ex05">

**练习 16.5。** 把平方半径 $R=r^2>0$ 当作参数，证明 $R\mapsto p(\sqrt R)$ 凸且不增，并说明某个最优乘子 $\lambda$ 给出的次梯度。在 $\lambda_0>0,\ b\in\operatorname{ran}M_{\lambda_0}$ 的情形，给出超过硬情形阈值后的精确线性式。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
