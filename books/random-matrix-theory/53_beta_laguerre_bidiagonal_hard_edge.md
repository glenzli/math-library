# 第五十三章　把双对角自由度延伸到任意正参数：Laguerre 谱和最小点

高斯矩形阵的双对角模型允许直接定义一个更大的正谱家族：只改变连接元的卡方参数，而不增加矩阵的对称性假设。从独立双对角变量到特征值需要两次换元：先经过正定三对角阵，再进入第五十一章的谱权重坐标。某个参数恰好消掉零端的幂权时，这个结果还能把最小正特征值与剩下的间距完全分离。

## 53.1　双对角坐标如何变成正定 Jacobi 坐标

固定整数 $p\ge1$、实数 $m>p-1$ 与 $\beta>0$。此处 $m$ 可以是非整数形状参数；仅当 $m\ge p$ 为整数且 $\beta=1,2$ 时才直接调用上章的真实高斯矩阵解释。由 (52.2) 定义相互独立的正变量 $x_j,y_j$ 及上双对角阵 $B$，其中任意正自由度 $d$ 的 $\chi_d^2$ 指具有形状 $d/2$、尺度二的 Gamma 变量。条件 $m>p-1$ 保证所有对角变量的自由度为正。设 $J=B^\mathsf TB$。

**引理 53.1（正三角因子的逐行 Jacobian）。** 在交错排列的坐标
$(x_1,y_1,\ldots,x_{p-1},y_{p-1},x_p)$ 和
$(a_1,b_1,\ldots,a_{p-1},b_{p-1},a_p)$ 下，$J=B^\mathsf TB$ 的换元绝对 Jacobian 为
$$
\left|\frac{\partial(a,b)}{\partial(x,y)}\right|
=2^p x_p\prod_{j=1}^{p-1}x_j^2.
\tag{53.1}
$$
这给出正双对角坐标到正定 Jacobi 矩阵的双射。

**证明。** 上章已算得 $a_j=x_j^2+y_{j-1}^2$、$b_j=x_jy_j$，$y_0=0$。在所给排列下导数阵为下三角，$a_j$ 对 $x_j$ 的导数为 $2x_j$，$b_j$ 对 $y_j$ 的导数为 $x_j$，连乘即得 (53.1)。任一正定 Jacobi 矩阵可从 $x_1=\sqrt{a_1}$ 开始，依次恢复 $y_j=b_j/x_j$、$x_{j+1}=\sqrt{a_{j+1}-y_j^2}$。根号内为正：若 $D_j$ 为左上 $j$ 阶子块的行列式、$D_0=1$，则
$$
D_{j+1}=a_{j+1}D_j-b_j^2D_{j-1},\qquad
a_{j+1}-y_j^2=D_{j+1}/D_j
$$
（归纳使用 $x_j^2=D_j/D_{j-1}$）。所有 $D_j>0$ 是正定性的必要条件。该递推给唯一的正因子，且正双对角阵恒可逆，其 Gram 矩阵确实正定，证毕。

## 53.2　需要记的是零端幂次和差值幂次

设 $\kappa=\beta(m-p+1)/2>0$、$c=\beta m/2>0$。

**定理 53.2（一般参数的双对角 Laguerre 模型）。** 由本章模型构成的有序谱 $0<\lambda_1<\cdots<\lambda_p$ 具有密度
$$
f(\lambda)\ \propto\ \Delta(\lambda)^\beta
\prod_{i=1}^p \lambda_i^{\kappa-1}e^{-c\lambda_i}.
\tag{53.2}
$$
若 $p\ge2$，由首坐标得到的谱权重独立于特征值，联合分布为所有参数均为 $\beta/2$ 的 Dirichlet 分布。$p=1$ 时权重固定为一。

**证明。** 共同尺度为 $1/\sqrt{\beta m}$ 的卡方半径给出 $(x,y)$ 的密度，除常数外为
$$
\exp\left(-c\left[\sum_j x_j^2+\sum_{j<p}y_j^2\right]\right)
\prod_{j=1}^p x_j^{\beta(m-j+1)-1}
\prod_{j<p} y_j^{\beta(p-j)-1}.
$$
从双对角坐标到 Jacobi 密度须除以 (53.1)；从 Jacobi 坐标到谱权重则乘上 (51.4) 的逆向 Jacobian，即 $\prod b_j/(2^{p-1}\prod_iw_i)$。对 $j<p$ 用 $b_j=x_jy_j$，将两个因子中的幂合并得到
$$
\prod_j x_j^{\beta(m-j+1)-2}\prod_{j<p}y_j^{\beta(p-j)}
=\left(\prod_j x_j^2\right)^{\kappa-1}\prod_{j<p} b_j^{\beta(p-j)}.
$$
括号是 $\det J=\prod_i\lambda_i$，指数里的平方和为 $\operatorname{Tr}J=\sum_i\lambda_i$。用 (51.1) 替换连接元的乘积，便得到 $\Delta^\beta$，以及与特征值无关的权重因子 $\prod_i w_i^{\beta/2-1}$。密度定义于有序正谱与正权重的积域上，因此归一后给出独立性和 (53.2)。$p=1$ 时直接读 $x_1^2$ 的 Gamma 密度，得到同一公式的空乘积情形。证毕。

在设定相同的归一化和实复类别后，$\beta=2$ 的实整数 $m\ge p$ 给出第二十五章的复 Wishart 密度。$\lambda_i^{\kappa-1}$ 决定趋近零时的单点权重变化，$\Delta^\beta$ 则控制两个特征值相互靠近时的相对权重。这两种幂不能混为同一尺度。

## 53.3　零端恰无幂权时，最小点与其余间距独立

**推论 53.3（指数硬边与独立平移谱）。** 在定理 53.2 的条件下，若 $\kappa=1$，则 $\lambda_1$ 服从速率 $cp=\beta m p/2$ 的指数分布，并且与 $(\lambda_2-\lambda_1,\ldots,\lambda_p-\lambda_1)$ 独立。若 $p\ge2$，后 $p-1$ 个平移间距的联合密度仍有 (53.2) 的形式，但指数参数为 $\kappa'=1+\beta$、指数衰减率仍为 $c$。

**证明。** 令 $u=\lambda_1>0$，$z_i=\lambda_{i+1}-u$（$1\le i\le p-1$）。这是一个绝对 Jacobian 为一的线性变换，定义域为 $u>0$ 与 $0<z_1<\cdots<z_{p-1}$ 的笛卡尔积。差值乘积分解成 $\bigl(\prod_i z_i\bigr)\Delta(z)$，和式变为 $pu+\sum_i z_i$。在 $\kappa=1$ 时没有额外的 $u$ 或 $u+z_i$ 的幂权，故密度分解成
$$
e^{-cp u}\ \times\ \Delta(z)^\beta\prod_i z_i^\beta e^{-c z_i}.
$$
归一化给出所述边际与独立性。$p=1$ 时第二因子没有变量，只剩速率 $c$ 的指数分布。证毕。

对复方阵 $m=p,\beta=2$，该结论给 $\mathbb P(\lambda_1>t)=\exp(-p^2t)$（$t\ge0$），与第二十五章在 Gram 除以 $m$ 后的归一化一致；这里还得到最小点与整体平移后谱的独立性。若想把平移后的 $p-1$ 个点写成上面的标准化模型，去掉一个点使参数 $m$ 换为 $m+1$ 才会得到 $\kappa'=1+\beta$；将剩余间距同时乘 $m/(m+1)$，指数率也换成 $\beta(m+1)/2$。对于一般 $\kappa$，被平移的幂权同时依赖于最小点和间距，这项精确分解便不再直接适用。

## 习题

[查看本章题解](SOLUTIONS.md#第五十三章)

<div data-mb-exercise="ch53-ex01">

**练习 53.1（什么矩阵尺寸刚好消掉幂权）。** 分别找出 $\beta=1$ 和 $\beta=2$ 时使 $\kappa=1$ 的整数 $m$，并给最小特征值的指数速率。若 $\beta=4$，推广模型里所需的实参数 $m$ 是多少？

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2（只有一个特征值时）。** 取 $p=1$，从密度 (53.2) 和双对角变量两条路分别求 $\lambda_1$ 的分布、均值和方差。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3（二维的最小点和间距）。** 取 $p=2,\kappa=1$，给出 $\lambda_1$ 和 $D=\lambda_2-\lambda_1$ 的独立边际，并计算两者的均值。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4（二维换元中不能漏掉一根对角元）。** 对 $p=2$，直接写出从 $(x_1,y_1,x_2)$ 到 $(a_1,b_1,a_2)$ 的导数矩阵并求 Jacobian。为什么这不是两条一维平方变换的乘积？

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5（自由度逼近零）。** 固定 $p\ge2,\beta>0$，当 $m\downarrow p-1$ 时证明 $\lambda_1(J)\to0$（依概率）。提示：找一个能使 $B$ 的前 $p-1$ 个输出坐标全为零的单位向量。

</div>
