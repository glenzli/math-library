# 第二十六章　重特征值怎样把 Grassmann 临界点连成临界子流形

在 $\mathbb R^3$ 中，取 $A=\operatorname{diag}(0,0,1)$。对一条直线取单位向量 $u$，其迹函数 $\operatorname{tr}(P_{\mathbb R u}A)=u_3^2$ 在整个水平面内的直线上都达到最小值。临界点并不是失去了一切二阶信息：沿水平面转动仍在极小值集合里，朝竖直方向倾斜则有严格正的二次项。对选取多个方向的 Grassmann 流形也一样，关键是分清所选子空间在各特征空间里分别占了多少维。

## 26.1 先把临界集按特征空间分开

设 $A$ 是 $\mathbb R^n$ 上的实对称算子，特征空间为 $V_1,\ldots,V_s$，对应互异的块特征值 $\mu_1<\cdots<\mu_s$，记 $d_a=\dim V_a$。固定 $0\le k\le n$，在实 Grassmann 流形 $\operatorname{Gr}(k,n)$ 上仍取 $f(E)=\operatorname{tr}(P_EA)$。当 $k=0$ 或 $k=n$ 时，流形只有一点；以下公式把零维的线性映射空间看成 $\{0\}$，也覆盖这两种情形。

由[第二十四章](24_real_grassmannian_trace_morse_hessian_and_indices.md)的微分公式，$E$ 临界当且仅当 $AE\subseteq E$。到 $V_a$ 的投影是多项式
$$
\prod_{b\ne a}\frac{A-\mu_b I}{\mu_a-\mu_b}.
$$
因此临界子空间含有自身每个向量在各 $V_a$ 中的分量，恰是直和 $E=\bigoplus_a E_a$，其中 $E_a\subseteq V_a$。反过来，任何这种直和都被 $A$ 保持。对满足 $0\le r_a\le d_a$、$\sum_a r_a=k$ 的整数向量 $\mathbf r=(r_1,\ldots,r_s)$，记
$$
C_{\mathbf r}=
\left\{\bigoplus_a E_a:\ E_a\in\operatorname{Gr}(r_a,V_a)\right\}.
\tag{26.1}
$$
这里 $\operatorname{Gr}(r_a,V_a)$ 指 $V_a$ 中的 $r_a$ 维子空间流形。每一整块 $C_{\mathbf r}$ 上，$f$ 的值恒为 $\sum_a r_a\mu_a$。

为核对临界集的光滑结构，固定 $E\in C_{\mathbf r}$，写 $W_a=V_a\cap E^\perp$，于是 $E^\perp=\bigoplus_a W_a$。邻近 $E$ 的子空间可写成 $X:E\to E^\perp$ 的图。记 $A_0=A|_E$、$A_1=A|_{E^\perp}$，则图被 $A$ 保持当且仅当 $A_1X=XA_0$：向量 $v+Xv$ 的像是 $A_0v+A_1Xv$，其第一分量决定图中的第二分量须为 $XA_0v$。分块后，这就是说只有 $X_{aa}:E_a\to W_a$ 可以非零。于是局部临界集恰是积 Grassmann 的图坐标，且 $C_{\mathbf r}$ 在临界集中是开且闭的；其嵌入由取直和给出。

每个实 Grassmann 因子连通。若它不是一点，任意两个子空间可由正交变换互相移到；如所选变换行列式为 $-1$，先在出发子空间中翻转一根基向量，不改变出发子空间，便可改用行列式为 $1$ 的变换。后者可用若干平面旋转化为恒等变换（逐列用平面旋转消去非对角分量，剩下成对的负对角项用角度 $\pi$ 消去），所以取这些旋转的连续路径即可连接两个子空间。因此 $C_{\mathbf r}$ 是临界集的一个连通分支。即使 $\sum_a r_a\mu_a=\sum_a r'_a\mu_a$，两个不同的维数向量也不会变成同一个分支。

## 26.2 二阶零方向恰是沿分支的方向

在临界点 $E$ 处沿用图坐标的投影公式。令 $X_{ba}:E_a\to W_b$ 表示 $X$ 的分块，则
$$
\begin{aligned}
f(\operatorname{graph}X)
&=\operatorname{tr}\!\left[(I+X^\mathsf T X)^{-1}
                 (A_0+X^\mathsf T A_1X)\right]\\
&= f(E)+\sum_{a,b=1}^s(\mu_b-\mu_a)\|X_{ba}\|_{\mathrm F}^2
           +O(\|X\|_{\mathrm F}^4).
\end{aligned}
\tag{26.2}
$$
这里 $\|\,\cdot\,\|_{\mathrm F}$ 是 Frobenius 范数。第二行来自 $(I+X^\mathsf T X)^{-1}=I-X^\mathsf T X+O(\|X\|_{\mathrm F}^4)$。迹中 $X^\mathsf T A_1X$ 给每块权重 $\mu_b$，$X^\mathsf T XA_0$ 给权重 $\mu_a$，没有不同块之间的交叉项。

**定理 26.2（重谱迹函数的 Morse–Bott 指标）。** 在 $C_{\mathbf r}$ 的任一点，Hessian 的核就是 $T_EC_{\mathbf r}$。记 $\lambda^-(\mathbf r)$、$\lambda^+(\mathbf r)$ 为法向 Hessian 的负、正指标，$\nu(\mathbf r)$ 为 Hessian 的零度，则
$$
\lambda^-(\mathbf r)=\sum_{b<a}r_a(d_b-r_b),\qquad
\lambda^+(\mathbf r)=\sum_{a<b}r_a(d_b-r_b),\qquad
\nu(\mathbf r)=\sum_a r_a(d_a-r_a).
\tag{26.3}
$$
特别地，$f$ 是 [Morse–Bott 函数](09_morse_bott_normal_forms_and_perturbations.md)。

**证明。** 由（26.2），Hessian 在每个分块上的系数为 $2(\mu_b-\mu_a)$；只有当 $b=a$ 时为零。前一节已辨认出这些且仅这些同块参数组成临界分支的切空间。每个分块的实维数是 $r_a(d_b-r_b)$，分别归入负、正、零三类就得到（26.3）。三类维数之和为 $k(n-k)$，因为它们覆盖了整个 $\operatorname{Hom}(E,E^\perp)$。这也证明了法向 Hessian 非退化；若 $A$ 为标量，唯一临界分支就是全流形、法空间为零，结论仍成立。

沿 $C_{\mathbf r}$ 变化时，$E_a$ 和 $W_b$ 分别构成向量丛 $S_a$ 和 $Q_b$：在积图坐标下，基准子空间的图给 $S_a$ 的局部平凡化，正交补给 $Q_b$ 的局部平凡化。图坐标切空间中的 Frobenius 度量使不同分块正交，故负法向丛具体是
$$
N^- C_{\mathbf r}\ \cong\ \bigoplus_{b<a}\operatorname{Hom}(S_a,Q_b).
\tag{26.4}
$$
公式给出的不只是每点有多少个下降坐标。把点沿临界分支绕一圈，下降方向也可能跟着扭转；习题 26.5 展示了秩一时已经会发生的情况。

## 26.3 两个平面方向怎样重新排队

看 $\operatorname{Gr}(2,5)$ 上的 $A=\operatorname{diag}(0,0,1,3,3)$。三个块的维数是 $(2,1,2)$。例如 $\mathbf r=(1,0,1)$ 先在最低、最高块各选一直线，临界分支是 $\mathbb RP^1\times\mathbb RP^1$。最高块内选中的方向可混向较低两个块中各一个未选方向，因此负指标为 $2$；低块的选中方向可混向中、高块中各一个未选方向，因此正指标也是 $2$。在原块内各转一条线，给出两个切向零方向。

将所有可能的维数向量代入（26.3），得到

| $\mathbf r$ | 临界值 | $\lambda^-$ | $\nu$ | $\lambda^+$ |
| --- | ---: | ---: | ---: | ---: |
| $(2,0,0)$ | $0$ | $0$ | $0$ | $6$ |
| $(1,1,0)$ | $1$ | $1$ | $1$ | $4$ |
| $(1,0,1)$ | $3$ | $2$ | $2$ | $2$ |
| $(0,1,1)$ | $4$ | $4$ | $1$ | $1$ |
| $(0,0,2)$ | $6$ | $6$ | $0$ | $0$ |

若希望把每个分支拆回孤立临界点，可在各 $V_a$ 内加入实对称扰动 $D_a$，使该块的特征值互异，同时保持块间的严格次序。具体取 $A_\epsilon|_{V_a}=\mu_a I+\epsilon D_a$，其中 $\epsilon>0$ 足够小；当 $s>1$ 时，令 $2\epsilon\max_a\|D_a\|$ 小于最小相邻块间距就够了。为便于计数，在第 $a$ 块把本征轴按新特征值递增编号。若第 $a$ 块选了位置 $i_{a,1}<\cdots<i_{a,r_a}$，则该临界点的指标为
$$
\lambda^-(\mathbf r)+\sum_{a=1}^s\sum_{\ell=1}^{r_a}(i_{a,\ell}-\ell).
\tag{26.5}
$$
原因是跨块的选中、未选中对正好给出（26.3）的负方向；同块内部按[第二十四章的逆序计数](24_real_grassmannian_trace_morse_hessian_and_indices.md)再加一次。以 $(1,0,1)$ 为例，两个二维块各有两种选法，同块贡献分别为 $0$ 或 $1$，故四个指标是 $2,3,3,4$。拆分时被打破的正是原先的两个 Hessian 零方向，跨块方向的符号保持不变。

对于实 Grassmann 流形，（26.5）仍然只数临界点，不能据此省略边界映射。换成复子空间时，同一个混合参数有两个实自由度，整数同调的计算会因此不同。

## 习题

<div data-mb-exercise="ch26-ex01">

**26.1.** 在 $\operatorname{Gr}(1,4)$ 上取 $A=\operatorname{diag}(0,0,2,2)$。辨认两个临界分支，求各自的正、负、零指标，并证明它们分别是全局极小值集和极大值集。

</div>

<div data-mb-exercise="ch26-ex02">

**26.2.** 在 $\operatorname{Gr}(2,4)$ 上取 $A=\operatorname{diag}(-2,0,0,2)$。找出临界值为零的全部连通分支，计算各自的 Hessian 指标。它们为什么没有因为临界值相同而连起来？

</div>

<div data-mb-exercise="ch26-ex03">

**26.3.** 将正文五维例子的特征值改为 $(0,\epsilon,1,3,3+\epsilon)$，其中 $0<\epsilon<1$。逐一写出 $\mathbf r=(0,1,1)$ 所属的孤立临界平面及指标，用全局下标直接复算一次。

</div>

<div data-mb-exercise="ch26-ex04">

**26.4.** 证明取正交补把 $C_{\mathbf r}$ 映成 $\operatorname{Gr}(n-k,n)$ 中的 $C_{\mathbf d-\mathbf r}$；用分块公式核对负指标与正指标互换、零度不变。说明这和迹函数的哪个恒等式一致。

</div>

<div data-mb-exercise="ch26-ex05">

**26.5.** 在 $\operatorname{Gr}(1,3)$ 上取 $A=\operatorname{diag}(0,1,1)$。在高特征块的临界分支 $C\cong\mathbb RP^1$ 上识别负法向线丛，并证明它没有处处非零的连续截面。可用 $u(\theta)=(0,\cos\theta,\sin\theta)$ 表示特征直线。

</div>
