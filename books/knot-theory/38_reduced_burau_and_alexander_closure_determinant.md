# 第三十八章　闭辫的 Burau 行列式，为什么还要除掉一段几何级数

一条辫子绕一圈，就是让有若干穿孔的圆盘走完一圈，每一股如何移动都可写成自由群的一个替换。把这些字作 Fox 微分，长辫就变成一串小矩阵的乘积。闭合时，要让替换前后的子午线相同，似乎直接取“单位矩阵减辫矩阵”的行列式就够了。然而还有一条原本不参与闭链的固定链，若忽略它在各层的总和，行列式会平白多出一个几何级数。

## 38.1 由自由群替换得到 Burau 矩阵

采用 Artin 生成元的约定
$$
\sigma_i(x_i)=x_i x_{i+1}x_i^{-1},\qquad
\sigma_i(x_{i+1})=x_i,\qquad
\sigma_i(x_j)=x_j\quad(j\ne i,i+1).
$$
这是穿孔盘的半扭转在子午线自由群上的作用；它保持总指数，也保持外边界词 $x_1\cdots x_n$。对一个辫自同构 $\beta$，定义 $B_\beta$ 的第 $i$ 列为 $\beta(x_i)$ 的[投影 Fox 导数列](37_fox_derivatives_and_meridional_alexander_presentations.md)。替换后的路径，每走一个原来的字母就跟着走该字母的新词；由于新词总指数仍为一，前缀的层号不变。所以对自同构的复合 $B_{\beta\gamma}=B_\beta B_\gamma$，其中 $\gamma$ 先作用。对单个 $\sigma_i$，仅第 $i,i+1$ 个坐标的块不等于单位块，是
$$
\begin{pmatrix}1-t&1\\ t&0\end{pmatrix}.
\tag{38.1}
$$
这个约定使用列向量；转置惯例会改写公式的摆法，不会改变相应的模块。$B_\beta$ 每列和为一，由 (37.2) 可知。因此闭链子模 $K=\ker(1,\ldots,1)$ 保持不变；写 $\bar B_\beta=B_\beta|_K$，称为这里的约化 Burau 矩阵。

## 38.2 闭合的关系来自辫轴填充

暂不填回辫轴。去掉闭辫本身以后，在每个角度得到一个 $n$ 次穿孔圆盘；绕完整一圈用 $\beta$ 粘回，成为穿孔盘的映射环面。若 $z$ 表示边界基点绕时间圈，van Kampen 给出共轭关系 $z^{-1}x_i z=\beta(x_i)$（采用相应的时间方向）。再填回辫轴时，$z$ 代表被填入的实心环面所杀掉的子午线，故真正的闭辫补空间有呈示
$$
\langle x_1,\ldots,x_n\mid \beta(x_i)x_i^{-1}=1,\ 1\le i\le n\rangle .
$$
以下设闭包是结，$x_i$ 都取同向子午线。由上一章，Alexander 模就是 $K/(B_\beta-I)\Lambda^n$。

记 $c_i=(B_\beta-I)e_i$。边界词不变，而它的投影导数列为
$$
d=(1,t,\ldots,t^{n-1})^{\mathsf T}.
$$
于是 $B_\beta d=d$，即 $\sum_i t^{i-1}c_i=0$。末项系数是单位 $t^{n-1}$，所以 $c_n$ 由其余列生成。以 $f_i=e_i-e_n$ 为 $K$ 的基，记 $\mathcal C$ 为 $c_1,\ldots,c_{n-1}$ 的坐标矩阵。这是 Alexander 模的一张方阵呈示，故 $\det\mathcal C$ 给出多项式（定到单位）。

## 38.3 为什么不能直接用约化行列式

$(B_\beta-I)f_i=c_i-c_n$。将 $c_n$ 用上述关系消去，令 $v$ 的第 $i$ 项为 $t^{i-n}$，得到
$$
\bar B_\beta-I=\mathcal C(I+v{\bf1}^{\mathsf T}),\qquad
\det(I+v{\bf1}^{\mathsf T})=
1+\sum_{i=1}^{n-1}t^{i-n}=t^{-(n-1)}(1+t+\cdots+t^{n-1}).
$$
第二个等式可直接逐列展开行列式：凡从两列选取同一向量 $v$ 的项都为零。整理符号与单位，即
$$
\Delta_{\widehat\beta}(t)\doteq
\frac{\det(I-\bar B_\beta)}{1+t+\cdots+t^{n-1}} .
\tag{38.2}
$$
商确实落在 Laurent 多项式环中，因为它本来就等于一个方阵呈示的行列式乘单位。分母不是任意的归一化偏好，恰是从原关系列换成闭链基差时引入的因子。

例如两股辫取 $\beta=\sigma_1^k$，$k$ 为奇数，闭包是一个结。唯一的闭链基 $e_1-e_2$ 由 (38.1) 乘以 $-t$，所以 $\Delta\doteq(1-(-t)^k)/(1+t)$。$k=3$ 时即 $1-t+t^2$，与上一章从三子午线呈示算出的结果一致。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 求 (38.1) 的逆矩阵块，分别核对正、负生成元都保列和以及外边界词对应的列 $d$。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 以 (38.2) 求两股辫 $\sigma_1^5$ 的闭包多项式，并检查 $t=1$ 时的值。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 在三股辫的闭链基 $(e_1-e_3,e_2-e_3)$ 中，求 $\beta=(\sigma_1\sigma_2^{-1})^2$ 的 Alexander 多项式。可先算 $\bar B_{\sigma_1\sigma_2^{-1}}$ 的迹与行列式。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 求两股负辫 $\sigma_1^{-3}$ 的闭包多项式，并明确写出它与 $\sigma_1^3$ 的结果相差的单位。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 对三股辫 $\sigma_1\sigma_2$，求 $\det(I-\bar B)$ 与 (38.2) 的商。这个例子为何能看出分母不是可有可无？

</div>

[查看本章题解](SOLUTIONS.md#第三十八章)
