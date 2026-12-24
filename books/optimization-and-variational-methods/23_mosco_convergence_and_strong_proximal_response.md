# 第二十三章　能量的极限允许弱收敛，近端点为什么会强收敛

普通的强拓扑变分极限只控制已经强收敛的序列。可是无限维空间中，一个有界近端点序列往往只能先取到弱收敛子列；振荡跑到越来越远的坐标后，原来的强下界便不一定看得见它们。Mosco 收敛让下界主动覆盖弱极限，恢复序列则仍用强收敛。这个不对称的搭配正好配合近端目标里的平方距离：先把能量比对到正确的极限，最后用强凸性把弱极限升级为范数收敛。

## 23.1 一个近端点附带一份全局二次证书

设 $H$ 为实 Hilbert 空间，$F:H\to(-\infty,+\infty]$ 为真、下半连续、凸函数；“真”指不恒为 $+\infty$ 且不取 $-\infty$。对 $\lambda>0$、$x\in H$ 定义
$$
 J_\lambda^F x=\operatorname*{arg\,min}_{y\in H}
       \left\{F(y)+\frac{\|y-x\|^2}{2\lambda}\right\},
 \qquad
 e_\lambda F(x)= F(J_\lambda^F x)+\frac{\|J_\lambda^F x-x\|^2}{2\lambda}.
 \tag{23.1}
$$
二者分别称为近端点和 Moreau 包络。

**命题 23.1（近端点存在、且控制差距）。** (23.1) 的近端点唯一存在。写 $y=J_\lambda^F x$，则 $a=(x-y)/\lambda$ 属于 $\partial F(y)$，并有
$$
 F(z)+\frac{\|z-x\|^2}{2\lambda}
       \ge e_\lambda F(x)+\frac{\|z-y\|^2}{2\lambda}
                    \qquad(z\in H).
 \tag{23.2}
$$
近端映射坚定非扩张，即
$$
 \|J_\lambda^F x-J_\lambda^F x'\|^2
 \le \langle J_\lambda^F x-J_\lambda^F x',x-x'\rangle .
 \tag{23.3}
$$

**证明。** 先以连续线性泛函严格分离一个位于闭凸上图下方的点 $(y_0,t_0)$（$F(y_0)$ 有限且 $t_0<F(y_0)$）与该上图。上图向正高度无界，分离方向的高度系数不能为负；而 $(y_0,F(y_0))$ 与被分离点的横坐标相同，这个系数也不能为零。将它归一化便得到 $F$ 的连续仿射下界。加上平方距离后，次水平集有界；且凸下半连续函数弱下半连续，因为闭凸次水平集也弱闭。由 Hilbert 空间有界列的弱子列紧性，直接法给极小点；平方项的严格凸性给唯一。

沿 $y+t(z-y)$（$0<t<1$）比对目标值并使用 $F$ 的凸性，得
$$
 0\le t(F(z)-F(y))+\frac t\lambda\langle y-x,z-y\rangle
                       +\frac{t^2}{2\lambda}\|z-y\|^2
$$
对每个有限值点 $z$ 成立。除以 $t$、令 $t\downarrow0$，得到 $F(z)\ge F(y)+\langle a,z-y\rangle$，即次梯度条件。将这个仿射下界和平方展开相加，即为 (23.2)；同一计算也说明次梯度条件足以刻画近端点。最后在 $y,y'$ 处给各自的次梯度不等式，交换测试后相加，得 $\langle (x-y)-(x'-y'),y-y'\rangle\ge0$，整理得到 (23.3)。$\square$

式 (23.2) 没有要求 $F$ 可微，也没有在暗中假设 $F$ 本身强凸；二次控制全来自近端项。

## 23.2 Mosco 定义的两种拓扑有各自任务

称真下半连续凸函数列 $F_n$ **Mosco 收敛**到 $F$，若同时有：

1. 对 $z_n\rightharpoonup z$，$F(z)\le\liminf_n F_n(z_n)$；
2. 对每个 $z$，存在恢复序列 $z_n\to z$（强），使 $\limsup_n F_n(z_n)\le F(z)$。

第二条在 $F(z)=+\infty$ 时没有内容；若 $F(z)<\infty$，两条合起来使恢复序列的函数值实际趋于 $F(z)$。第十七章的强 $\Gamma$ 收敛只用强收敛序列检验第一条，在无限维时较弱。比如 $H=\ell^2$、$F_n(x)=\langle e_n,x\rangle$，对所有强趋于 $x$ 的 $x_n$ 都有 $F_n(x_n)\to0$；但 $-e_n$ 弱趋于零，其能量恒为 $-1$，故不 Mosco 收敛到零。

## 23.3 近端问题不用另假设所有原能量共同强制

**定理 23.2（Mosco 收敛推出强近端收敛）。** 若 $F_n$ Mosco 收敛到 $F$，对每个固定 $\lambda>0$、$x\in H$，
$$
        J_\lambda^{F_n}x\longrightarrow J_\lambda^Fx\ \text{强},
        \qquad
        e_\lambda F_n(x)\longrightarrow e_\lambda F(x).
 \tag{23.4}
$$

**证明。** 记 $y_n=J_\lambda^{F_n}x$、$y=J_\lambda^Fx$、$E_n=e_\lambda F_n(x)$。取 $y$ 的强恢复序列 $z_n$，由于 $F(y)$ 有限，比较近端目标值可得 $\limsup_n E_n\le e_\lambda F(x)$；也得 $F_n(z_n)$ 与 $E_n$ 从上统一有界（忽略不重要的有限前缀）。

先证 $y_n$ 有界。若沿某子列 $d_n=\|y_n-z_n\|\to\infty$，则 $F_n(y_n)=E_n-\|y_n-x\|^2/(2\lambda)$，其值至多为一个常数减去与 $d_n^2$ 同阶的量。令
$$
                   b_n=z_n+(y_n-z_n)/d_n.
$$
$b_n$ 有界，可沿进一步子列取得弱极限；然而由凸性
$$
       F_n(b_n)\le (1-1/d_n)F_n(z_n)+(1/d_n)F_n(y_n)
                       \longrightarrow-\infty .
$$
这与弱下界和 $F$ 不取 $-\infty$ 矛盾，故 $y_n$ 有界。第一条弱下界同样适用于子列：对漏掉的索引用该弱极限补齐，完整序列仍弱收敛，而完整极限下确界不大于所选子列的。

现取实现 $\liminf E_n$ 的子列，并进一步取 $y_n\rightharpoonup y_*$。Mosco 的弱下界与平方距离的弱下半连续性给
$$
 \liminf E_n\ge F(y_*)+\|y_*-x\|^2/(2\lambda)
                                \ge e_\lambda F(x).
$$
因此近端值收敛。再在 (23.2) 中以恢复序列 $z_n$ 测试 $F_n$ 的近端点：左边趋于 $e_\lambda F(x)$，而 $E_n$ 同样趋于它，所以 $\|z_n-y_n\|\to0$。由于 $z_n\to y$ 强，近端点强收敛。$\square$

强近端响应的原因不是先验假定了 $y_n$ 的强紧性，而是近端问题的平方差将已经逼近的能量差变成了位置误差。历史来源可读 [Mosco 的原始凸集与变分不等式论文](https://doi.org/10.1016/0001-8708(69)90009-7)。

## 习题

<div data-mb-exercise="ch23-ex01">

**23.1** 令 $F(y)=a\cdot y+b$，其中 $a\in H$、$b\in\mathbb R$。求 $J_\lambda^F x$ 和 $e_\lambda F(x)$，并说明 (23.2) 在此例中的差距是否恰等于给出的平方项。

</div>

<div data-mb-exercise="ch23-ex02">

**23.2** 在 $H=\ell^2$ 令 $C_n=\{x:\langle e_n,x\rangle=0\}$，$F_n=\iota_{C_n}$，取集合内值零、外部值 $+\infty$。证明 $F_n$ Mosco 收敛到全空间上的零函数，并核对每个近端点的强收敛。

</div>

<div data-mb-exercise="ch23-ex03">

**23.3** 对正文的线性函数 $F_n(x)=\langle e_n,x\rangle$，证明其强 $\Gamma$ 极限为零而非 Mosco 极限。求近端点和包络，说明失败具体体现在哪里。

</div>

<div data-mb-exercise="ch23-ex04">

**23.4** 在 $\ell^2$ 令
$$
    F_n(x)=\frac12\sum_{j\ge1}a_{n,j}|x_j|^2,\qquad
    F(x)=\frac12\sum_{j\ge1}a_j|x_j|^2,
$$
其中所有系数非负且有限，$a_{n,j}\to a_j$ 对每个 $j$，不假设全局一致有界。证明 Mosco 收敛，并给出近端点的坐标公式。

</div>

<div data-mb-exercise="ch23-ex05">

**23.5** 若 $F_n$ Mosco 收敛到 $F$ 且输入也在变化，$x_n\to x$ 强，证明对同一固定 $\lambda$ 有 $J_\lambda^{F_n}x_n\to J_\lambda^Fx$ 强。只需应用 (23.3) 和 (23.4)，不要另假设目标的梯度一致有界。

</div>

[本章习题解答](SOLUTIONS.md#第二十三章)
