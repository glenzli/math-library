# 第二十六章　粗空间和检验空间不一样时，粗校正还是能量投影吗

前面的 Galerkin 粗网格校正选择同一个粗空间提供校正函数并检验残差。这使粗校正成为能量正交投影。本章允许两者不同，形成 Petrov–Galerkin 粗校正。即使原线性方程具有对称正定矩阵，新粗系统也可能不是对称正定的，此时决定可解性和范数的是两个子空间的交叉奇异值。我们在有限维正定内积空间中精确计算斜投影的范数、准最优常数和额外能量项。

## 26.1　两类粗空间及最小交叉奇异值

设 $A$ 是 $n\times n$ 实对称正定矩阵，在 $\mathbb R^n$ 上取能量内积与范数
$$
 (x,y)_A=x^\mathsf T Ay,\qquad \|x\|_A^2=(x,x)_A .
$$
设试探空间 $V$ 与检验空间 $W$ 均为 $k$ 维（$1\le k<n$）。分别选它们的 $A$-正交归一基矩阵 $U,Z\in\mathbb R^{n\times k}$，即 $U^\mathsf T AU=Z^\mathsf T AZ=I$，共同的正交性只针对此各自子空间，不假定两个子空间相同。

定义交叉矩阵和 inf-sup 常数
$$
 C=Z^\mathsf T AU,\qquad
 \gamma=\inf_{\substack{v\in V\\\|v\|_A=1}}
     \sup_{\substack{w\in W\\\|w\|_A=1}}|(w,v)_A| .
 \tag{26.1}
$$
若写 $v=Ua,w=Zb$，归一条件即 $\|a\|_2=\|b\|_2=1$，且 $(w,v)_A=b^\mathsf TCa$。固定 $a$ 对 $b$ 取最大得 $\|Ca\|_2$。因此 $\gamma=\sigma_{\min}(C)$，且 $0\le\gamma\le1$，不依赖各自正交基的选取。它反映试探空间在检验空间上的最弱投影方向。

## 26.2　Petrov–Galerkin 方程的充要可解条件

令 $Ax=b$ 为原线性方程，$x_0$ 为当前近似，误差 $e=x-x_0$，残差 $r=b-Ax_0=Ae$。要求粗校正 $v\in V$ 满足粗检验条件
$$
 (w,e-v)_A=0\qquad\text{对所有 }w\in W .
 \tag{26.2}
$$
将试探函数写为 $v=Ua$，便得到通常的粗系统
$$
 Ca=Z^\mathsf T r .
 \tag{26.3}
$$

**定理 26.1（可解性与斜投影）。** 以下条件等价：
1. 对任意 $e\in\mathbb R^n$，(26.2) 有唯一粗校正；
2. $\gamma>0$；
3. $V\cap W^{\perp_A}=\{0\}$；
4. $\mathbb R^n=V\oplus W^{\perp_A}$。

若这些条件成立，误差的粗校正为
$$
 Qe,\qquad Q=UC^{-1}Z^\mathsf T A
 \tag{26.4}
$$
且 $Q^2=Q$、$\operatorname{ran}Q=V$、$\ker Q=W^{\perp_A}$。

**证明。** 右端 $Z^\mathsf T Ae$ 随 $e$ 遍历所有 $\mathbb R^k$，因为取 $e=Zb$ 即为 $b$。故唯一可解等价于 $C$ 可逆，亦即最小奇异值 $\gamma>0$。若 $v=Ua\in W^{\perp_A}$，则 $Ca=0$，故第三条等价于矩阵无核。由于 $V$ 和 $W^{\perp_A}$ 维数和为 $n$，第三、四条等价。

在可逆情况下，(26.3) 的解给出 (26.4)。$QU=U$ 因为 $Z^\mathsf T AU=C$，同时 $Q$ 的像包含于 $V$。又由于 $UC^{-1}$ 单射，$Qe=0$ 等价于 $Z^\mathsf T Ae=0$，即 $e$ 与 $W$ 能量正交。这也证明 $Q^2=Q$。证毕。

若 $\gamma=0$，至少存在非零粗校正函数在所有检验方向上都给零，因此原方程即使完全正定，Petrov–Galerkin 粗系统仍不能唯一确定校正。若 $V=W$，$Q$ 则还原通常的 $A$-正交投影。

## 26.3　斜投影及剩余投影的范数恰为 $1/\gamma$

记 $P=UU^\mathsf T A$ 为 $V$ 上的能量正交投影；算子范数统一为 $\|M\|_A=\sup_{x\ne0}\|Mx\|_A/\|x\|_A$。

**定理 26.2（精确稳定常数）。** 若 $\gamma>0$，有
$$
 \|Q\|_A=\|I-Q\|_A=\frac1\gamma .
 \tag{26.5}
$$
对任意 $e$，Petrov–Galerkin 校正后的误差满足
$$
 \|(I-Q)e\|_A\le\frac1\gamma\|(I-P)e\|_A
 =\frac1\gamma\inf_{v\in V}\|e-v\|_A.
 \tag{26.6}
$$
常数 $1/\gamma$ 在所有 $e$ 上是最优的。

**证明。** $U$ 将 Euclidean 系数等距地送入能量空间，$Z^\mathsf T A$ 的算子范数为一，且它在 $\{Zb:\|b\|_2=1\}$ 上能取得所有单位系数。故 (26.4) 给
$$
 \|Q\|_A=\|C^{-1}\|_2=1/\gamma.
$$
再在正交分解 $V\oplus V^{\perp_A}$ 下，以两组能量正交归一坐标表示 $Q$。由其在 $V$ 上为恒等且像在 $V$ 中，存在矩阵 $D:V^{\perp_A}\to V$，使
$$
 Q=\begin{pmatrix}I&D\\0&0\end{pmatrix},\qquad
 I-Q=\begin{pmatrix}0&-D\\0&I\end{pmatrix}.
 \tag{26.7}
$$
第一式的非零行块与自身转置相乘给 $I+DD^\mathsf T$，故平方算子范数为 $1+\|D\|_2^2$。第二式将 $(v,z)$ 送到 $(-Dz,z)$，其范数平方为 $\|Dz\|^2+\|z\|^2$；令 $v=0$ 并选 $z$ 为最大奇异向量，得到同一平方算子范数。所以
$$
 \|D\|_2=\sqrt{\gamma^{-2}-1},
 \qquad \|I-Q\|_A=1/\gamma.
 \tag{26.8}
$$
并且 $(I-Q)P=0$，故 $(I-Q)e=(I-Q)(I-P)e$。再由正交投影的最优逼近性质，得 (26.6)。选 $e$ 完全位于 $V^{\perp_A}$ 且为 $D$ 的最大奇异向量即可取得 (26.6) 的等号。证毕。

注意 $\gamma=1$ 当且仅当 $D=0$，等价于 $Q=P$。后者的核为 $V^{\perp_A}$，所以也当且仅当 $V=W$。除这一正交情形外，纯斜校正的剩余算子范数严格大于一。

## 26.4　额外能量来自一个可以单独识别的分量

**推论 26.3（正交误差和斜误差精确分解）。** 对任意 $e$，
$$
 \|(I-Q)e\|_A^2
   =\|(I-P)e\|_A^2+\|Q(I-P)e\|_A^2 .
 \tag{26.9}
$$

**证明。** 将 $e=Pe+z$，$z=(I-P)e\in V^{\perp_A}$。因 $QPe=Pe$，有 $(I-Q)e=z-Qz$。而 $Qz\in V$，所以 $z$ 和 $Qz$ 能量正交。应用勾股恒等式即得。证毕。

该分解指出：试探空间外真正剩下的误差仍是 $z$，但斜投影会额外产生一个试探空间内的误差 $-Qz$。它正是正交粗校正不会出现的分量。若只知道剩余算子的总范数，(26.9) 则提供了进一步的诊断量。

二维例子取 $A=I$，$V=\operatorname{span}(e_1)$，$W=\operatorname{span}((\cos\theta,\sin\theta)^\mathsf T)$，其中 $0\le\theta<\pi/2$。于是
$$
 C=\cos\theta,\quad Q=\begin{pmatrix}1&\tan\theta\\0&0\end{pmatrix},\quad
 I-Q=\begin{pmatrix}0&-\tan\theta\\0&1\end{pmatrix}.
$$
在误差 $e=e_2$ 上，原能量范数一，校正后范数 $\sqrt{1+\tan^2\theta}=1/\cos\theta$。角度趋于直角时，虽然 $V,W$ 各自仍是一维且原 $A=I$，粗校正范数却无界增长。

## 26.5　给定检验数据误差时的放大常数

**定理 26.4（粗系统误差传递）。** 设 $\gamma>0$，粗系统右端 $Z^\mathsf T Ae$ 被改为 $Z^\mathsf T Ae+\delta$；若新系统仍精确求解，所得校正相对于原校正的能量范数误差不超过
$$
 \left\|UC^{-1}\delta\right\|_A
 \le \frac{\|\delta\|_2}{\gamma}.
 \tag{26.10}
$$
这一上界的常数锐。若近似系数 $a_{\rm app}$ 的原粗系统残差是 $\rho=Z^\mathsf T Ae-Ca_{\rm app}$，则相对于精确粗校正的误差同样至多 $\|\rho\|_2/\gamma$。

**证明。** 从两个线性系统相减，新旧系数差为 $C^{-1}\delta$，对应试探函数差为 $UC^{-1}\delta$。其能量范数恰为系数 Euclidean 范数，利用逆矩阵范数便得 (26.10)；取实现最大奇异值的单位数据方向可取等。原残差情形由 $a-a_{\rm app}=C^{-1}\rho$ 得到。证毕。

本节的 $\delta$ 是以检验空间能量正交归一基表示的数据误差。若改用任意缩放的粗基，需把基的 Gram 矩阵带入范数；不能直接将某个未归一粗矩阵的最小奇异值当成相同的几何常数。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1　一个不可解粗系统。** 取 $A=I$、$V=\operatorname{span}(e_1)$、$W=\operatorname{span}(e_2)$。求 $C,\gamma$，并分别找一个没有粗校正的误差和一个具有多解的误差。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2　二维斜校正。** 在第26.4节例子中取 $\theta=\pi/3$，计算 $Q,\|Q\|_A,\|I-Q\|_A$。给出达到 (26.6) 等号的单位误差。

</div>

<div data-mb-exercise="ch26-ex03">

**26.3　加权内积的归一。** 设 $A=\operatorname{diag}(4,1)$，$V=\operatorname{span}(e_1)$，$W=\operatorname{span}((1,2)^\mathsf T)$。求两组能量归一基、$C$ 和 $\gamma$，再计算 $Q$。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4　误差的两部分。** 对 $Q=\begin{pmatrix}1&2\\0&0\end{pmatrix}$ 及 $A=I$，取 $e=(3,4)^\mathsf T$。求 $P$、$(I-Q)e$，核对 (26.9) 的两项。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5　粗数据的精确放大。** 假设某两个能量归一粗空间的交叉矩阵为 $\operatorname{diag}(1,1/10)$。求 $\gamma,\|Q\|_A$；取数据误差 $\delta=(0,1/100)^\mathsf T$，求所得校正误差的能量范数。

</div>

[查看本章题解](SOLUTIONS.md#第二十六章)
