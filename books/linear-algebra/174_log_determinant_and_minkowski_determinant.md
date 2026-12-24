# 第一百七十四章　对数行列式的严格凹性与 Minkowski 行列式不等式

正定矩阵的行列式记录了各个正谱方向伸缩倍数的乘积。与迹不同，它不是线性函数，因此矩阵求和时的比较需要额外的结构。对数行列式将乘积转化为谱上的对数和，而行列式的几何平均则保留了矩阵整体缩放的齐次性。本章通过正定合同及标量凹凸不等式，证明对数行列式的严格凹性与 Minkowski 行列式不等式，并区分正定与半正定、严格凹性与齐次凹性的不同取等条件。

## 174.1 对数行列式的严格凹性

设 $A\in\mathbb C^{n\times n}$ 为 Hermitian 正定矩阵（$n\ge1$）。其全体特征值严格为正，所以 $\det A>0$，$\log\det A$ 定义良好。若 $A,B$ 正定，$0\le t\le1$，则 $tA+(1-t)B$ 仍正定。

**定理174.1。** 对正定矩阵 $A,B$，
$$
\log\det(tA+(1-t)B)
\ge t\log\det A+(1-t)\log\det B.
\tag{174.1}
$$
若 $0<t<1$，等号成立恰当且仅当 $A=B$。

**证明。** 利用 $A$ 的唯一正定平方根，定义
$$
C=A^{-1/2}BA^{-1/2}.
$$
这是 Hermitian 正定矩阵，故有正特征值 $\mu_i$（$1\le i\le n$）。注意这里是合同变换，不是任意相似；但行列式乘法给
$$
\det C=\frac{\det B}{\det A},\qquad
\det(tA+(1-t)B)=\det A\cdot\det(tI+(1-t)C).
$$
对后一矩阵使用谱分解，于是
$$
\log\det(tA+(1-t)B)
=\log\det A+\sum_i\log(t+(1-t)\mu_i).
$$
因为标量 $\log$ 在正实数上严格凹，
$$
\log(t+(1-t)\mu_i)\ge t\log1+(1-t)\log\mu_i.
$$
求和得到
$$
\log\det(tA+(1-t)B)
\ge\log\det A+(1-t)\log\det C
=t\log\det A+(1-t)\log\det B.
$$
若 $0<t<1$，每一项标量不等式取等恰当且仅当 $\mu_i=1$。因每项误差非负，合并取等要求所有 $\mu_i=1$，由 $C$ Hermitian 得 $C=I$，所以 $B=A$。反向显然。$\square$

它也可看成定理173.3对严格凹函数 $\varphi(s)=\log s$ 的应用，但这里的合同证明进一步明确了两个正定矩阵的相对谱如何进入不等式，不要求 $A$ 与 $B$ 交换。

## 174.2 几何平均尺度与 Minkowski 不等式

对 Hermitian 半正定矩阵 $A$，定义
$$
D(A)=(\det A)^{1/n}.
$$
它非负，且对 $c\ge0$ 满足 $D(cA)=cD(A)$，即正齐次。这区别于 $\log\det$。

**定理174.2（Minkowski 行列式不等式）。** 对任意同阶 Hermitian 半正定矩阵 $A,B$，
$$
D(A+B)\ge D(A)+D(B).
\tag{174.2}
$$
若 $A,B$ 都正定，等号成立当且仅当 $B=cA$，其中 $c>0$。

**证明。** 先设 $A,B$ 正定，再令 $C=A^{-1/2}BA^{-1/2}$，特征值 $\mu_i>0$。由合同下的行列式乘法，
$$
D(A+B)=D(A)\left(\prod_i(1+\mu_i)\right)^{1/n},
\quad
D(B)=D(A)\left(\prod_i\mu_i\right)^{1/n}.
$$
函数 $\psi(x)=\log(1+e^x)$ 在实数上严格凸，因为 $\psi''(x)=e^x/(1+e^x)^2>0$。对数值 $x_i=\log\mu_i$ 应用 Jensen 不等式，
$$
\frac1n\sum_i\log(1+\mu_i)
\ge
\log\left(1+\exp\left(\frac1n\sum_i\log\mu_i\right)\right).
$$
指数函数递增，因此
$$
\left(\prod_i(1+\mu_i)\right)^{1/n}
\ge1+\left(\prod_i\mu_i\right)^{1/n}.
$$
乘上 $D(A)>0$，得到 (174.2)。严格凸 Jensen 的等号条件为全部 $\log\mu_i$ 相同（$n=1$ 时自动成立），即全部 $\mu_i=c>0$，因此 $C=cI$，等价于 $B=cA$。反向当 $B=cA$，由正齐次性显然等号成立。

若 $A,B$ 仅半正定，给任意 $\varepsilon>0$，$A+\varepsilon I$、$B+\varepsilon I$ 都正定。应用前一步，
$$
D(A+B+2\varepsilon I)
\ge D(A+\varepsilon I)+D(B+\varepsilon I).
$$
行列式连续，非负实数的 $n$ 次方根连续，令 $\varepsilon\to0^+$ 即得一般半正定情形。$\square$

最后这一步只推广了不等式本身。若矩阵奇异，等号条件可能不再是正比例。例如在三维空间中，取 $\operatorname{diag}(1,0,0)$ 与 $\operatorname{diag}(0,1,0)$，二者不成比例，但它们及其和的行列式全零，所以等号成立。正定时的取等刻画不能直接沿极限推广到奇异情形。

## 174.3 凹性及其不同的取等含义

**推论174.3。** 函数 $D(A)=(\det A)^{1/n}$ 在半正定锥上为凹函数：
$$
D(tA+(1-t)B)\ge tD(A)+(1-t)D(B)
\quad(0\le t\le1).
\tag{174.3}
$$

**证明。** 对半正定矩阵 $tA$ 和 $(1-t)B$ 应用定理174.2，再用正齐次性得
$$
D(tA+(1-t)B)\ge D(tA)+D((1-t)B)
=tD(A)+(1-t)D(B).
$$
这就是凹性。$\square$

当 $A,B$ 正定且 $0<t<1$，(174.3) 由 Minkowski 不等式的取等判据给出：等号当且仅当 $(1-t)B=c(tA)$ 对某个 $c>0$ 成立，等价于 $B$ 与 $A$ 正比例。所以 $D$ 在每条正射线上线性，不是整个正定锥上的严格凹函数。反过来，$\log\det$ 在正定锥上严格凹，即使 $B=cA$ 而 $c\ne1$ 也不取等。

对两种函数比较时，必须区分加法凹性和齐次性：$\det A$ 本身一般不凹；例如对 $n\ge2$ 的 $A=I_n$、$B=2I_n$ 和 $t=1/2$，行列式的值为 $(3/2)^n$，严格小于 $(1+2^n)/2$（来自标量 $s^n$ 的严格凸性）。

## 174.4 固定迹或定向方向上的行列式界

正谱的算术平均与几何平均给
$$
D(A)\le\frac1n\operatorname{tr}A
$$
对半正定 $A$ 成立，且当全部特征值相同才取等。因此在迹固定为 $\tau>0$ 的半正定矩阵中，行列式最大值为 $(\tau/n)^n$，并由 $A=(\tau/n)I$ 唯一取得。这里若某个特征值为零，则 $D(A)=0<\tau/n$，不可能成为最大值。

此外，对于正定矩阵 $A,B$，若 $A\preceq B$，那么 $C=A^{-1/2}BA^{-1/2}\succeq I$，其所有特征值至少为1，故 $\det C\ge1$。因此
$$
\det B=\det A\det C\ge\det A.
$$
若 $B\ne A$，则 $C\ne I$，至少一个特征值大于1，所以严格不等号成立。这给出正定锥上行列式关于 Löwner 序的严格单调性。半正定情形可用 $A+\varepsilon I,B+\varepsilon I$ 取极限得单调性，但可能由于两个矩阵均奇异而失去严格性。

## 习题

<div data-mb-exercise="ch174-ex01">

**174.1** 取 $A=\operatorname{diag}(1,4)$、$B=\operatorname{diag}(4,1)$，显式计算 $t=1/2$ 时 (174.1) 的两边，并说明为何严格不等。

</div>

<div data-mb-exercise="ch174-ex02">

**174.2** 对前题的 $A,B$，计算 Minkowski 行列式不等式的两侧，说明虽然两个行列式相等，矩阵不成正比例仍使不等式严格。

</div>

<div data-mb-exercise="ch174-ex03">

**174.3** 若 $A$ 为正定矩阵，$B=3A$，计算 $\det(A+B)^{1/n}$ 与 $D(A)+D(B)$，再判断当 $t=1/2$ 时对数行列式凹性是否取等。

</div>

<div data-mb-exercise="ch174-ex04">

**174.4** 构造两个不成比例的 $3\times3$ 半正定矩阵，使 Minkowski 行列式不等式取等，并说明为何正定情形的取等判据不能直接推广。

</div>

<div data-mb-exercise="ch174-ex05">

**174.5** 在全体迹为12的 $3\times3$ Hermitian 半正定矩阵中求行列式最大值及唯一最优矩阵，再判断限制为奇异矩阵时的最大行列式。

</div>
