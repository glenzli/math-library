# 第二百零六章　边界图的度数一等距元与 AF 角自同态

此前我们计算了自由群边界交叉积的规范 AF 核、K 群、KMS 态及其 III 型弱闭代数。这里将图中每个字母顶点上的自环合在一起，得到一个规范度数为一的等距元。它的值域投影是规范 AF 核中迹严格小于一的投影，并且通过共轭把整个 AF 核等距地送到这个投影的角代数上。因此整个边界交叉积可以由 AF 核与单个等距元生成。本章进一步计算这份角自同态在每层 Bratteli 矩阵块、维数群和唯一迹上的作用，明确指出一个适用的离散尺度分解从何而来。

## 206.1　从自环之和得到度数一等距元

设 $E$ 为第 196 章不回溯字图，$d=2r\ge4$、$q=d-1$。仍以 $B=C(\partial F_r)\rtimes_r F_r$ 和 $\mathcal F=B^\gamma$ 分别记边界交叉积及规范 AF 核。对每个字母 $s\in\mathcal D$，因 $s\ne s^{-1}$，图均有一条自环 $(s,s)$，其边部分等距元记为 $S_{s,s}$。

定义
$$
v=\sum_{s\in\mathcal D} S_{s,s},\qquad
p=\sum_{s\in\mathcal D} p_{ss}.
$$

**命题 206.1（规范度数一等距元）。** 有
$$
v^*v=1,\quad vv^*=p,\quad
\gamma_z(v)=zv,\qquad
\tau_\mathcal F(p)=1/q.
\tag{206.1}
$$
特别地 $v$ 不是酉元。

**证明。** 不同边的部分等距元满足 $S_e^*S_f=0$ 若 $e\ne f$，而自环 $(s,s)$ 初始投影为 $p_s$，所以
$$
v^*v=\sum_s S_{s,s}^*S_{s,s}=\sum_s p_s=1.
$$
另一方面，各 $S_{s,s}$ 的初始投影互相正交，故 $S_{s,s}S_{t,t}^*=0$ 对 $s\ne t$。因此 $vv^*=\sum_s S_{s,s}S_{s,s}^*=p$，其中由图边的边界实现可知值域为长度二柱 $[ss]$ 的投影。规范作用对每条边乘上 $z$，从而 $\gamma_z(v)=zv$ 且 $p$ 固定。第 203 章 AF 核唯一归一迹（或第 199 章 KMS 态）给每个长度二柱权为 $1/(d q)$，所以 $\tau_{\mathcal F}(p)=d/(d q)=1/q<1$。故 $p\ne1$，等距元 $v$ 非酉。证毕。

在边界几何上，$v$ 对不同首字母的柱各自添加同一个首字母：若边界点以 $s$ 起始，所选自环将它送到以 $ss$ 起始的边界点。其全部值域只覆盖重复首字母的柱分割，而不是整个边界。

## 206.2　AF 核上的角自同态

定义
$$
\theta:\mathcal F\to\mathcal F,\qquad \theta(a)=v a v^*.
$$

**定理 206.2（真角同构与迹缩放）。** $\theta$ 是单射星同态，且
$$
\theta(\mathcal F)=p\mathcal Fp,\qquad
\theta(1)=p,\qquad
\tau_\mathcal F(\theta(a))=q^{-1}\tau_\mathcal F(a).
\tag{206.2}
$$
其逆向角映射为 $p\mathcal Fp\ni b\mapsto v^*bv\in\mathcal F$。

**证明。** 由于 $v$ 规范度数为一，$a$ 度数为零时 $v a v^*$ 的总度数为零，所以 $\theta(a)\in\mathcal F$；同理 $v^*bv\in\mathcal F$ 当 $b\in\mathcal F$。$v^*v=1$ 保证 $\theta$ 保持乘法与伴随且单射，因为 $v^*\theta(a)v=a$。又 $\theta(a)$ 两侧乘 $p$ 不变，所以其像包含于 $p\mathcal Fp$。反向若 $b=p b p$，则 $v^*bv\in\mathcal F$ 且 $\theta(v^*bv)=pbp=b$，得角满射及逆。

由规范 KMS 态 $\phi$ 的逆温 $\log q$，度数一元素 $v$ 满足 $\alpha_{i\log q}(v)=q^{-1}v$。故
$$
\tau_\mathcal F(v a v^*)=\phi(v a v^*)=\phi(a v^*\alpha_{i\log q}(v))
=q^{-1}\phi(a v^*v)=q^{-1}\tau_\mathcal F(a)
$$
先对整解析的 $a\in\mathcal F$（度数零故皆整解析）成立。证毕。

记 $p_n=v^n v^{*n}$，则 $\theta^n(a)=v^n a v^{*n}$ 是 $\mathcal F$ 到 $p_n\mathcal Fp_n$ 的星同构；其迹为 $q^{-n}$ 倍，且 $p_{n+1}\le p_n$，因为 $p_{n+1}=v^n p v^{*n}\le v^n v^{*n}$. 各投影均非零，且由于迹严格递减，均为严格真包含。于是获得一列具有精确几何迹刻度的 AF 真角。

## 206.3　单等距元生成整个边界图代数

**命题 206.3（每个齐次分量的角表达）。** 定义规范度数空间 $B_k=\{x:\gamma_z(x)=z^k x\}$。则对 $n\ge0$，
$$
B_n=\mathcal Fv^n,\qquad B_{-n}=v^{*n}\mathcal F .
\tag{206.3}
$$

**证明。** 若 $x\in B_n$，则 $x v^{*n}$ 的总规范度数为零，属于 $\mathcal F$；由 $v^{*n}v^n=1$，$x=(xv^{*n})v^n$，故 $B_n\subseteq\mathcal F v^n$。反向向量的度数由乘积度数相加得，故等式成立。对该等式取伴随即得负度数式。证毕。

**推论 206.4（AF 核与一个等距元生成）。** $B=C^*(\mathcal F,v)$。对 GNS 弱闭代数 $M$ 及其正规中心化子 $N=\mathcal F''$，同样有 $M=(N\cup\{v\})''$。

**证明。** 规范齐次路径多项式的有限线性张成在 $B$ 中范数稠密，(206.3) 说明每个齐次成分皆属于 $C^*(\mathcal F,v)$，故它覆盖整个 $B$。反向构造显然在 $B$ 内。再取弱闭包，$B\subseteq(N\cup\{v\})''\subseteq M$，因此等于 $M$。证毕。

同时对 $N$ 共轭 $x\mapsto vxv^*$ 也是到 $pNp$ 的正常星同构：$N$ 是模周期作用的固定点，$v$ 度数一，故两个角公式与定理 206.2 同样适用。中心化子迹为正规态限制，由 $\mathcal F$ 的弱稠密性，迹缩放公式也延拓到 $N$。这里没有要求 $v$ 本身在中心化子中，它正提供非零的模度数。

## 206.4　角自同态在 Bratteli 层与维数群上的作用

以 $\mathcal F_n$ 为等长路径矩阵块层。若 $\lambda$ 为长 $n$ 的图路径、起点为 $s(\lambda)$，记其前添加该起点自环后的路径为 $(s(\lambda),s(\lambda))\lambda$，记简写 $c\lambda$。

**命题 206.5（每块秩保持、层级移位）。** 对等长同终点路径 $\lambda,\kappa$，
$$
\theta(S_\lambda S_\kappa^*)
=S_{c\lambda}S_{c\kappa}^*.
\tag{206.4}
$$
因此 $\theta(\mathcal F_n)\subset\mathcal F_{n+1}$。在各层秩向量识别下，一个终点为 $t$ 的旧秩一投影，经 $\theta$ 后仍是终点 $t$ 的新秩一投影。

**证明。** 由 $S_\lambda=p_{s(\lambda)}S_\lambda$，乘积 $vS_\lambda$ 中只有自环 $(s(\lambda),s(\lambda))$ 那一项不为零，因为其初始投影恰匹配路径起点。故 $vS_\lambda=S_{c\lambda}$，类似 $vS_\kappa=S_{c\kappa}$，两式相乘即得 (206.4)。新路径长增加一，终点完全不变；且原路径可由删除新增首环唯一恢复，故对应矩阵单位送到同一终点新块中的一个矩阵角。特别对角的秩一投影送到新块的秩一投影，证毕。

注意：普通层包含 $\mathcal F_n\hookrightarrow\mathcal F_{n+1}$ 通过附加一条末边来复制原块，连接矩阵为 $C$；而 $\theta$ 附加一条确定的首环，只把原块送到对应的新块之一个角，所以在层级秩坐标下为恒等矩阵而不是 $C$。

**定理 206.6（角自同态的 K 群作用）。** 对第 202 章有理实现 $\Gamma=\bigcup_n C^{-n}\mathbb Z^d$，
$$
\theta_*:K_0(\mathcal F)\to K_0(\mathcal F),\qquad
\theta_*(y)=C^{-1}y.
\tag{206.5}
$$
这是群与序结构的自同构，但不固定序单位：$\theta_*(\mathbf1)=q^{-1}\mathbf1$。

**证明。** 任一个 K 类可由某层整数秩向量 $z$ 表示，其有理坐标为 $y=C^{-n}z$。命题 206.5 说明 $\theta$ 将该秩向量复制到第 $n+1$ 层的相同坐标 $z$，所以有理坐标变成 $C^{-(n+1)}z=C^{-1}y$，得到公式。由 $\Gamma$ 的定义，$C^{-1}\Gamma=\Gamma$（$\Gamma$ 乘以 $C$ 亦稳定），故这是群自同构。第 203 章正锥由 $S(y)>0$ 或 $y=0$ 判定；$S(C^{-1}y)=q^{-1}S(y)$，因为 $C$ 的列和等于 $q$，所以它及其逆均保持正锥。最后 $C^{-1}\mathbf1=q^{-1}\mathbf1$，确非原序单位。证毕。

这个序群自同构对应 C* 代数上一个非含幺角同态，而不是 AF 核的含幺自同构。它的尺度缩放将用于下一章通过归纳极限扩张出一个非含幺 AF 代数，并在那里把真角同态延拓为真正的尺度自同构。

## 习题

[查看本章题解](SOLUTIONS.md#第二百零六章)

<div data-mb-exercise="ch206-ex01">

**练习 206.1（自环等距元的值域）。** 对 $F_2$ 写出 $v$ 和 $p$ 的各项，并求 $p$ 及 $1-p$ 的唯一迹值。

</div>

<div data-mb-exercise="ch206-ex02">

**练习 206.2（迭代角的迹）。** 对 $F_3$，计算 $p_1,p_2,p_3$ 的迹，并求正交差投影 $p_1-p_3$ 的迹。

</div>

<div data-mb-exercise="ch206-ex03">

**练习 206.3（齐次元素的核系数）。** 若 $x\in B_3$，构造 $a\in\mathcal F$ 使 $x=a v^3$，并给出条件 $a p_3=a$。说明这种满足条件的 $a$ 唯一。

</div>

<div data-mb-exercise="ch206-ex04">

**练习 206.4（路径矩阵单位的首环扩展）。** 在 $F_2$ 的图中，取路径 $\lambda=(a,b)$ 与 $\kappa=(b,b)$。写出 $\theta(S_\lambda S_\kappa^*)$ 的两个新路径，并说明其终点和度数。

</div>

<div data-mb-exercise="ch206-ex05">

**练习 206.5（K 类及其尺度）。** 对 $F_2$，计算 $\theta_*(e_a)$ 和 $\theta_*(\mathbf1)$ 的有理坐标，以及各自的维数群迹值，核对迹缩放公式。

</div>
