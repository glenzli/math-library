# 第七章　子空间夹角决定分裂收敛速度

在一张纸上画两条相交直线。从一个点出发，先关于第一条线反射，再关于第二条线反射，得到的点只转了方向，离交点还是一样远。取旧点与转过之后的点的中点，距离才会变短。同样的事情发生在高维，但不同方向的夹角往往不一样。要算清楚最慢的一部分，不能把高维空间当成只有一个夹角的平面；要先找出哪些方向各自组成一个能独立计算的平面。

## 7.1 两条直线：又转又缩

设 $H$ 是有限维实内积空间，$U,V$ 为线性子空间。记 $P_U,P_V$ 为正交投影，$R_U=2P_U-I$、$R_V=2P_V-I$。由第四章命题 4.5，对任意 $\gamma>0$，法锥算子 $N_U,N_V$ 的预解分别是 $P_U,P_V$。因此按第六章的次序，先反射 $U$ 再反射 $V$，
$$
T=\tfrac12(I+R_VR_U),\qquad T_\lambda=I+\lambda(T-I).
$$

先在 $\mathbb R^2$ 取 $U=\operatorname{span}(1,0)$、$V=\operatorname{span}(\cos\theta,\sin\theta)$，其中 $0<\theta<\pi/2$。写 $c=\cos\theta$、$s=\sin\theta$，记 $\mathsf{Rot}_\theta$ 为逆时针转角 $\theta$ 的矩阵。因为 $P_V$ 的矩阵是列向量 $(c,s)^{\mathsf T}$ 与行向量 $(c,s)$ 的乘积，而 $R_U=\operatorname{diag}(1,-1)$，所以
$$
R_VR_U=
\begin{pmatrix}2c^2-1&-2cs\\2cs&2c^2-1\end{pmatrix}
=\mathsf{Rot}_{2\theta},\qquad
T=
\begin{pmatrix}c^2&-cs\\cs&c^2\end{pmatrix}
=c\,\mathsf{Rot}_\theta.
$$
每轮 $T$ 先转 $\theta$、再乘 $c$，二者顺序可换。故 $\|T^k x\|=c^k\|x\|$，不只是上界。两条线几乎平行时 $c$ 接近 $1$，衰减很慢；而线若恰好重合，则原线上每一点本来就是交点，算的是另一个问题。

**例题 7.1（一轮距离与投影距离）。** 若 $V$ 沿 $(4,3)$ 方向、$x_0=(1,0)$，则 $c=4/5$、$s=3/5$，所以
$$
x_1=(16,12)/25,\qquad x_2=(112,384)/625.
$$
第二轮后主迭代离原点 $16/25$，第一次投影 $P_Ux_2$ 离原点却只有 $112/625$。因此主迭代的精确范数收缩不能直接当成每个投影向量的等式。

## 7.2 从一个对称算子找出平面

记
$$
M=U\cap V,\qquad N=U^\perp\cap V^\perp,\qquad
D_U=U\cap V^\perp,\qquad D_V=V\cap U^\perp.
$$
$M$ 是真正想找的交集，$N$ 是两次投影都看不到的方向。这两种方向对主迭代而言都会保留。

**引理 7.2（同时分块）。** 令 $K:U\to U$ 为 $Ku=P_U P_V u$。它是自伴算子，特征值在 $[0,1]$。在 $K$ 的每个严格介于 $0$ 和 $1$ 之间的特征值所对应的特征空间内取一组正交归一基；将这些基向量统一记作 $u_j$，相应特征值记为 $c_j^2$，其中 $0<c_j<1$。令
$$
s_j=\sqrt{1-c_j^2},\quad v_j=P_Vu_j/c_j,\quad
w_j=(v_j-c_j u_j)/s_j,\quad E_j=\operatorname{span}(u_j,w_j).
$$
则 $H$ 是下列各子空间的正交直和：
$$
H=M\oplus N\oplus D_U\oplus D_V\oplus\bigoplus_j E_j.
$$
$P_U,P_V$ 保持这些块；在 $E_j$ 上分别是投到 $\mathbb R u_j$、$\mathbb R v_j$。

**证明。** 对 $u,\widetilde u\in U$，$\langle u,K\widetilde u\rangle=\langle P_Vu,P_V\widetilde u\rangle$。因此 $K$ 自伴，且 $0\le\langle u,Ku\rangle=\|P_Vu\|^2\le\|u\|^2$。等号表明 $1$ 特征空间是 $M$，$0$ 特征空间是 $D_U$：投影不损失范数时向量已在 $V$，投影为零时向量正交于 $V$。

中间特征向量满足 $\langle P_Vu_i,P_Vu_j\rangle=c_j^2\langle u_i,u_j\rangle$，故 $v_j$ 正交归一；又 $P_Uv_j=c_j u_j$，所以 $w_j\in U^\perp$ 且由定义可得 $\langle w_i,w_j\rangle=\delta_{ij}$。于是 $E_j$ 彼此正交。直接算得
$$
P_Vu_j=c_jv_j,\qquad
P_Vw_j=\frac{v_j-c_j P_Vu_j}{s_j}=s_j v_j.
$$
由此在每个 $E_j$ 上，两投影正好是引理所说的两个线投影。$M,D_U$ 也分别在两投影下保持。

令 $H_0$ 为 $M,D_U$ 与所有 $E_j$ 的正交补。因为已经列举了 $U$ 的全部特征方向，所以 $H_0\subseteq U^\perp$。自伴性让 $P_V$ 保持 $H_0$，故 $H_0$ 可按 $P_V$ 的值与余项拆成 $(H_0\cap V)\oplus(H_0\cap V^\perp)$。两项分别就是 $D_V,N$：反向包含只需检查 $D_V$ 正交于每个 $w_j$，这由 $y\in D_V$ 时 $\langle y,v_j\rangle=\langle y,P_Vu_j\rangle/c_j=\langle y,u_j\rangle/c_j=0$ 得到；$N$ 同时正交于 $u_j,v_j$，于是也正交于 $w_j$。由此得到完整分块。

## 7.3 哪一个夹角算数

**定义 7.3（Friedrichs 夹角）。** 定义 $\theta_F\in[0,\pi/2]$ 使
$$
c_F=\cos\theta_F
=\sup\{|\langle u,v\rangle|:\ u\in U\cap M^\perp,\ v\in V\cap M^\perp,\ \|u\|=\|v\|=1\}.
$$
若集合为空，约定 $c_F=0$。减去公共方向 $M$ 是关键，否则只要交集非零，直接对所有单位向量取上确界就总能得到 $1$。

**定理 7.4（精确范数与最近点）。** 令 $F=M\oplus N$。对于每个整数 $k\ge1$，
$$
\operatorname{Fix}T=F,\qquad
\|T^k-P_F\|_{\mathrm{op}}=c_F^k,\qquad 0\le c_F<1.
$$
一般地，给定 $0<\lambda<2$，令 $\rho_\lambda$ 是下列数的最大值：每个 $E_j$ 给出 $\sqrt{1-\lambda(2-\lambda)s_j^2}$；若 $D_U\oplus D_V\ne\{0\}$，再纳入 $|1-\lambda|$；若无可取的数，令 $\rho_\lambda=0$。则 $\rho_\lambda<1$，且
$$
\|T_\lambda^k-P_F\|_{\mathrm{op}}=\rho_\lambda^k,\qquad
P_U T_\lambda^k x_0\longrightarrow P_Mx_0.
$$
这里 $\|\cdot\|_{\mathrm{op}}$ 是算子在单位球上的最大输出范数。若 $F^\perp\ne\{0\}$，固定松弛量中 $\lambda=1$ 给出最小的 $\rho_\lambda$。

**证明。** 对任意 $u\in U\cap M^\perp$，$P_Vu\in V\cap M^\perp$，因为对 $m\in M$ 有 $\langle P_Vu,m\rangle=\langle u,m\rangle=0$。若 $P_Vu\ne0$，配对的最大值是 $\|P_Vu\|$，由 $v=P_Vu/\|P_Vu\|$ 取得；若投影恒为零或集合为空，$c_F=0$。而 $\|P_Vu\|^2=\langle u,Ku\rangle$ 在去掉 $M$ 的单位球上的最大值是最大的中间特征值（若没有中间特征值，则为零）。因此 $c_F=\max_j c_j$，空族时取零。

由引理 7.2，在 $M,N$ 上两次反射复合为恒等，所以 $T_\lambda$ 为恒等；在 $D_U,D_V$ 上复合为负恒等，所以 $T=0$，$T_\lambda=(1-\lambda)I$。在 $E_j$ 取基 $(u_j,w_j)$，用第一节的计算：
$$
T_\lambda|_{E_j}=
\begin{pmatrix}1-\lambda s_j^2&-\lambda c_js_j\\
\lambda c_js_j&1-\lambda s_j^2\end{pmatrix}.
$$
此矩阵转动再缩放的范数因子平方为 $(1-\lambda s_j^2)^2+(\lambda c_js_j)^2=1-\lambda(2-\lambda)s_j^2$。每次迭代均按该因子缩短任意块内向量，故 $k$ 次恰好是其 $k$ 次幂。所有非固定块因子严格小于 $1$。正交直和上的最大范数取自最慢块，证明了算子等式；$\lambda=1$ 时非固定块因子正好是 $c_j$ 或零。由于 $P_U P_F=P_M$，投影极限随即成立。最后 $\lambda(2-\lambda)=1-(\lambda-1)^2$ 在 $\lambda=1$ 唯一最大，故所有存在的非固定块同时在那里最快。

这个有限维证法刻画的是整个空间上最坏方向的误差，不意味着每一个初点都经历最慢速度。经典更一般的结论与投影误差另见 [Bauschke 等人的原论文](https://arxiv.org/abs/1309.4709)。

## 7.4 平移与交替投影

若 $C=p+U$、$D=p+V$ 是有公共点 $p$ 的仿射子空间，则 $P_Cx=p+P_U(x-p)$，$P_D$ 同理。把旧点减去 $p$，算法就变为前述线性迭代。于是第一次投影极限为
$$
p+P_M(x_0-p)=P_{C\cap D}x_0,
$$
而主迭代极限是 $p+P_F(x_0-p)$，可有额外的共同法向分量。这个平移论证必须找到同一个 $p\in C\cap D$；不相交的两组约束不能这样化回去。

还可比较一种从 $u_0\in U$ 出发的办法：先投到 $V$、再投回 $U$。每做一轮便在 $U$ 上施加 $K$，故 $u_k=K^k u_0$；减去 $P_Mu_0$ 后，最坏误差因子是 $c_F^{2k}$。这里一轮的定义、起点所在集合和测量的误差都已给定；不能把两个幂指数的比较说成所有可行性问题中任一算法总是更快。

## 习题

[查看本章题解](SOLUTIONS.md#第七章)

<div data-mb-exercise="ch07-ex01">

**7.1** 在 $\mathbb R^2$ 取 $U=\mathbb R(1,0)$、$V=\mathbb R(3,4)$。求 $T$ 的矩阵，从 $x_0=(0,5)$ 出发求 $x_1,P_Ux_1$ 及主迭代的精确一轮范数比。若从同一 $x_0$ 先关于 $V$ 反射再关于 $U$ 反射并与出发点 $x_0$ 取中点，答案哪里改变？

</div>

<div data-mb-exercise="ch07-ex02">

**7.2** 在 $\mathbb R^4$ 的标准基 $e_1,e_2,e_3,e_4$ 下取 $U=\operatorname{span}(e_1,e_2)$、$V=\operatorname{span}(e_1,(3e_2+4e_3)/5)$，从 $x_0=(1,0,5,2)$ 出发。求 $M,N,F,c_F$ 与 $x_1$，并比较主迭代与第一次投影的极限。

</div>

<div data-mb-exercise="ch07-ex03">

**7.3** 取 $U=\mathbb R e_1\subset V=\operatorname{span}(e_1,e_2)\subset\mathbb R^3$。求 $T_\lambda$ 的矩阵，检验一般松弛量的精确误差因子，解释为什么定义 7.3 仍给出 $c_F=0$。

</div>

<div data-mb-exercise="ch07-ex04">

**7.4** 在 $\mathbb R^4$ 令 $U=\operatorname{span}(e_1,e_3)$、$V=\operatorname{span}((e_1+\sqrt3\,e_2)/2,(3e_3+4e_4)/5)$。求两个中间平面的因子、$\lambda=1/2$ 时的 $\rho_\lambda$，以及从 $U$ 出发的交替投影一轮的最坏因子。对松弛分裂，哪一平面中的初点达到最坏误差？

</div>

<div data-mb-exercise="ch07-ex05">

**7.5** 在 $\mathbb R^2$ 取 $C=\{(r,1):r\in\mathbb R\}$、$D=\{(r,r+1):r\in\mathbb R\}$，从 $x_0=(2,3)$ 用 $\lambda=1$ 开始。求 $x_1,x_2$ 以及 $P_Cx_1,P_Cx_2$。本例是否说明投影点一旦到交集，以后就会保留在那里？

</div>
