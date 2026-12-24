# 第三十七章　复仿射 Grassmannian 中，两个格点台阶怎样变成一个二次锥

第二十三章用局部域中的格构造了一棵树。现在把剩余域换成复数，并且不把格按同倍伸缩认同；曾经只用来数「多少个选择」的线，便变成一整个射影空间。本章把前两个长度层写成确切的代数簇：长度一是射影直线，长度二是一座带一个锥顶的曲面。这样下一章才有空间计算卷积忘掉中间格时究竟压缩了什么。

## 37.1　有限窗口中的格与稳定子空间

设 $\mathcal O=\mathbb C[[t]]$，$\mathcal K=\mathbb C((t))$，$L_0=\mathcal O^2$。这里的 $GL_2$ 仿射 Grassmannian 的复点是 $\mathcal K^2$ 中的 $\mathcal O$-格；也可写为 $GL_2(\mathcal K)/GL_2(\mathcal O)$，因为一个格的两元素基可看成可逆矩阵，而基变换正好是右侧的 $GL_2(\mathcal O)$。我们只用满足 $t^rL_0\subseteq L\subseteq L_0$ 的有限段，并给所讨论的闭包取约化结构，不需要先定义整个无穷维概形。

令 $V=L_0/tL_0\cong\mathbb C^2$。模掉 $t^rL_0$ 后，格 $L$ 对应于有限向量空间 $L_0/t^rL_0$ 内一个对乘 $t$ 稳定的子空间 $W$；反过来将 $W$ 取原像便给格。固定 $\dim_\mathbb C(L_0/L)$ 时，$W$ 的维数固定。稳定条件可写成重言子空间经乘 $t$ 后在重言商上为零，因而在相应 Grassmann 概形中是闭条件。

长度一时，$L_0/L$ 是被 $t$ 杀掉的一维空间，故所有格满足 $tL_0\subset L\subset L_0$，而 $L/tL_0$ 是 $V$ 中一条线。这一层因此等于 $\mathbf P(V)=\mathbf P^1$。$GL_2(\mathcal O)$ 经约化作用，每条线都可变到坐标线，所以它是单个闭轨道，对应余权标签 $(1,0)$，即某坐标格被 $t$ 缩小一次。

## 37.2　长度二的两种格只差是否被一次 $t$ 杀掉

长度二时，DVR 的初等因子给商 $\mathcal O/t^2$ 或 $\mathcal O/t\oplus\mathcal O/t$，对应格轨道 $(2,0)$ 与 $(1,1)$。后者只有 $L=tL_0$ 一个点：若 $t$ 杀掉 $L_0/L$，则 $L\supseteq tL_0$，两者余长度都是二。前者中 $t^2L_0\subseteq L$，故所有格都落在 $r=2$ 的窗口。用常数项和一次项将窗口写成 $V\oplus tV$，令 $W=L/t^2L_0$，则 $W$ 为二维且乘 $t$ 稳定。若 $W\ne tV$，其在 $V$ 上的投影必为一条线 $\ell$：投影不能是二维，否则 $tW=tV\subset W$，与 $W=tV$ 时投影为零矛盾；投影为零又恰为 $W=tV$。于是 $W\cap tV=t\ell$。对任一 $l\in\ell$，将其在 $W$ 中提升为 $l+tu$，$u\bmod\ell$ 独立于提升，给出 $\ell\to V/\ell$ 的线性映射。反过来这张映射和 $t\ell$ 决定 $W$。由此开轨道是
$$
 \operatorname{Tot}\bigl(\operatorname{Hom}(\mathcal O(-1),V/\mathcal O(-1))\bigr)
 \simeq\operatorname{Tot}\bigl(\mathcal O_{\mathbf P^1}(2)\bigr).
\tag{37.1}
$$
这不是把某条有限域上的树做成复代数簇，而是同一格模型在复数上展示了额外几何。

**定理 37.1（长度二的 Schubert 二次锥）。** 上述长度二约化闭包同构于
$$
 Q_2=\{[A:B:C:D]\in\mathbf P^3: AC=B^2\}.
\tag{37.2}
$$
开轨道 $(2,0)$ 是补去锥顶 $o=[0:0:0:1]$；锥顶对应 $L=tL_0$，即 $(1,1)$。

**证明。** 取 $V\oplus tV$ 的有序基 $(e_1,e_2,te_1,te_2)$。在开轨道，选
$$
 l=l_1e_1+l_2e_2,\qquad
 u=u_1e_1+u_2e_2,\qquad W=\langle l+tu,tl\rangle.
$$
对两列取楔积，在 Plücker 坐标中得到
$$
 p_{12}=0,\quad
 (p_{13},p_{14},p_{23},p_{24},p_{34})
  =(l_1^2,l_1l_2,l_1l_2,l_2^2,u_1l_2-u_2l_1).
$$
所以这条 Grassmann 线性截面给 $A=p_{13},B=p_{14}=p_{23},C=p_{24},D=p_{34}$，二平面的 Plücker 方程便是 $AC=B^2$。任一非锥顶点都至少有 $A$ 或 $C$ 非零：若两者均为零，则 $B=0$。当 $A\ne0$，在该图归一到 $A=1$，令 $l=(1,B)$，$u=(0,-D)$，即可恢复给定点；$C\ne0$ 的图同理。锥顶由 $W=tV$ 实现，亦是开轨道的极限，例如让 $[A:B:C:D]=[s:0:0:1]$ 中的 $s$ 趋于零。于是上述有限 Grassmann 轨道闭包与该二次锥在 Plücker 嵌入中有同样的闭点；按约化结构，它们相同。$\square$

在 $D=1$ 的仿射图上，锥顶方程就是 $AC-B^2=0$。三项一阶导数只在原点全为零，所以它是唯一奇点。另一种看法是 $A=u_0^2,B=u_0v_0,C=v_0^2$，其坐标环为 $\mathbb C[u_0,v_0]^{\{\pm1\}}$：偶总次单项式由这三个生成，关系正好是 (37.2)。下一章将看到，这个奇点的上方恰好多出一条射影直线。

## 习题

[查看本章题解](SOLUTIONS.md#第三十七章)

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对 $\ell=[1:b]$，写出长度一格 $L$ 的一组 $\mathcal O$ 基。若改用 $\ell=[a:1]$，再写一组基，说明两图重叠时给的是同一个格。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 在 $A\ne0$ 与 $C\ne0$ 两张图上分别取 $l=(1,b)$、$l'=(a,1)$，并选 $u=(0,c)$、$u'=(c',0)$。在重叠处计算 $a,c'$ 如何依赖 $b,c$，直接核对 $\mathcal O(2)$ 的过渡。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 求格 $L=\mathcal Oe_1\oplus t^2\mathcal Oe_2$ 的 Plücker 坐标。求 $L=tL_0$ 的对应坐标，并解释二者为什么不在同一 $GL_2(\mathcal O)$ 轨道。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 证明 $D=1$ 图的二次锥在原点处 Zariski 切空间维数为三，实际局部维数为二。再独立检验不变环 $\mathbb C[u_0,v_0]^{\{\pm1\}}$ 的生成元和唯一关系。

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 对每个长度二格乘以 $t$。计算新格相对于 $L_0$ 的余长度与两种标签，并辨认新闭包中对应的锥顶。

</div>
