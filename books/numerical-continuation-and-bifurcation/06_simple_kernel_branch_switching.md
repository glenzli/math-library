# 第六章　平凡支还在，怎样找到另一条支

在折点附近，上一章换了一个横截面，就能继续沿着同一条解曲线走。现在考虑另一种情况：即使参数一直在改变，$u=0$ 仍然是解；同时，另一条解曲线可能在某个参数上从它旁边分出来。如果只把原方程交给校正程序，$u=0$ 本来就完全满足残差要求，程序在这条支上前进，并不表示找到了另一条支。

要换支，先找出线性化漏掉的一个状态方向。这个方向上的位移大小用一个标量记录，其余状态由仍能解开的方程决定。最后，再把已经知道的那条平凡支从剩余方程里除掉。除法在分岔点本身也要有定义，否则正好在最想启动的地方失效。

## 6.1　状态的余量与方程的余量是两件事

设 $F(u,\lambda)$ 是原点附近从 $\mathbb R^n\times\mathbb R$ 到 $\mathbb R^n$ 的 $C^r$ 映射，其中 $n\ge1$、$r\ge2$，并有 $F(0,\lambda)=0$ 对所有充分小的 $\lambda$ 成立。若已知的是 $u=u_0(\lambda)$，可用新状态 $u-u_0(\lambda)$ 先把该支搬到零支；换坐标后再对新方程取导数。令
$$
A=D_uF(0,0),\qquad \operatorname{rank}A=n-1.
$$
选非零向量 $k$ 张成 $\ker A$。选线性泛函 $\alpha$ 满足 $\alpha(k)=1$，令 $E=\ker\alpha$。于是每个状态唯一写作 $u=sk+w$，其中 $s=\alpha(u)$ 是振幅，$w\in E$。另选非零线性泛函 $\ell$ 满足 $\ker\ell=\operatorname{ran}A$，并选向量 $b$ 使 $\ell(b)=1$。映射 $Pz=z-b\ell(z)$ 将输出投影到 $\operatorname{ran}A$。$\alpha$ 量的是状态振幅，$\ell$ 检查的是方程留下的残差；这里不要求 $\ell(k)\ne0$。

**命题 6.1（降成一个标量方程）。** 在上述条件下，原点附近的方程 $PF(sk+w,\lambda)=0$ 对 $w\in E$ 有唯一的附近解 $w=w(s,\lambda)$，它为 $C^r$，且 $w(0,\lambda)=0$、$\partial_s w(0,0)=0$。令
$$
g(s,\lambda)=\ell F(sk+w(s,\lambda),\lambda).
\tag{6.1}
$$
附近的解 $F(u,\lambda)=0$ 恰好由 $g(s,\lambda)=0$ 与 $u=sk+w(s,\lambda)$ 给出。

**证明。** $A|_E:E\to\operatorname{ran}A$ 是同构：若 $w\in E$ 且 $Aw=0$，则 $w$ 是 $k$ 的倍数，而 $\alpha(w)=0$ 迫使 $w=0$；两空间维数都是 $n-1$。投影方程在 $w$ 方向的导数正是 $A|_E$，所以用有限维隐函数定理（第一章所引用定理的多参数版本，以 $(s,\lambda)$ 为自由参数）得到 $w$。当 $s=0$ 时，零向量对每个小 $\lambda$ 解该方程，局部唯一性就给出 $w(0,\lambda)=0$。在原点对 $s$ 求导，得 $A|_E\,\partial_s w=-PAk=0$，于是 $\partial_s w(0,0)=0$。最后，输出同时满足 $PF=0$ 和 $\ell F=0$ 等价于 $F=PF+b\ell F=0$，所以没有丢掉原方程。

这一步只降了平衡方程。一般不能从中写出 $\dot s=g(s,\lambda)$：函数 $w(s,\lambda)$ 让一组平衡方程成立，但该图像未必在原动力系统的时间演化下不变。

## 6.2　除去已知支，留下待求的支

由 $g(0,\lambda)=0$，可用微积分基本定理把 $g$ 写成
$$
g(s,\lambda)=s h(s,\lambda),\qquad
h(s,\lambda)=\int_0^1\partial_s g(\theta s,\lambda)\,d\theta .
\tag{6.2}
$$
$h$ 为 $C^{r-1}$，在 $s=0$ 仍有明确定义。此处 $g=0$ 当然包含零支；$h=0$ 则是非零支可能出现的条件。记
$$
\beta=\ell\bigl(D_{u\lambda}F(0,0)[k]\bigr),\qquad
\gamma=\tfrac12\ell\bigl(D_u^2F(0,0)[k,k]\bigr).
\tag{6.3}
$$
这里的 $D_{u\lambda}F$ 先把 $D_uF$ 随参数求导，再作用到状态方向 $k$。

**定理 6.2（简单核的非零分支）。** 在命题 6.1 的条件下，若 $\beta\ne0$，则在适当的小邻域内，原方程的解集恰由零支和一条 $C^{r-1}$ 分支组成。该分支可取振幅 $s$ 作参数：
$$
\lambda=\Lambda(s),\qquad
u=sk+w(s,\Lambda(s)),\qquad
\Lambda(0)=0,\quad
\Lambda'(0)=-\gamma/\beta .
\tag{6.4}
$$
过原点时，状态部分的切向量是 $k$。若 $\gamma\ne0$，则对每个充分小的非零 $\lambda$，原点附近除零支外恰有一个非零解。

**证明。** 在 $(0,0)$ 有 $g_s=0$，因为 $Ak=0$、$w_s=0$。由 (6.2)，$h(0,0)=g_s(0,0)=0$，$h_\lambda(0,0)=g_{s\lambda}(0,0)$，$h_s(0,0)=g_{ss}(0,0)/2$。对 (6.1) 计算这些导数：$w(0,\lambda)=0$ 给出 $w_\lambda(0,0)=0$，$w_s(0,0)=0$，而任何形如 $\ell A$ 乘 $w$ 的高阶导数的项都为零。因此
$$
g_{s\lambda}(0,0)=\beta,\qquad \tfrac12g_{ss}(0,0)=\gamma .
$$
当 $\beta\ne0$ 时，隐函数定理把附近 $h=0$ 的全部解写为 $\lambda=\Lambda(s)$，并由求导得到 (6.4)。结合命题 6.1 和 (6.2)，所有解正是两支的并集。振幅 $\alpha(u)=s$ 保证非零振幅时 $u\ne0$。在原点对分支的状态求导，$w_s$ 和 $w_\lambda$ 都为零，故得到 $k$。若 $\gamma\ne0$，则 $\Lambda'(0)\ne0$，一维隐函数定理让非零支也可用 $\lambda$ 参数化；进一步缩小邻域后，每个小非零参数对应唯一的非零振幅。

$\beta\ne0$ 检验的是参数改变时，原来缺失的方程是否能沿核方向恢复。$\gamma$ 决定刚启动的非零支相对参数方向的倾斜。若 $\gamma=0$，本定理仍给出一条非零分支，但不能用它的一阶信息决定在哪一侧能够固定参数求得非零解。

## 6.3　真正切换时，校正的是除法后的方程

在原点，$F_\lambda(0,0)=0$，所以 $D_{(u,\lambda)}F(0,0)=[A\ \ 0]$ 只有秩 $n-1$。像简单折点那样再添一条横截条件，增广矩阵的秩至多为 $n$，达不到 $n+1$；不是只要把横截面转一个方向就能解决。可以固定振幅 $s$ 不为零，从状态写法 $u=s(k+z)$ 出发，校正的是 $z\in E$ 和 $\lambda$。

**命题 6.3（在零振幅仍可计算的切换方程）。** 对小的 $s,z,\lambda$ 定义
$$
\widehat F(z,\lambda;s)=\int_0^1 D_uF(\theta s(k+z),\lambda)[k+z]\,d\theta .
\tag{6.5}
$$
当 $s\ne0$，它正是 $F(s(k+z),\lambda)/s$；当 $s=0$，它是 $D_u F(0,\lambda)[k+z]$。在定理 6.2 的条件下，$\widehat F=0$ 对每个足够小的 $s$ 有唯一的附近校正解 $(z(s),\lambda(s))$，并在 $s\ne0$ 时给出定理 6.2 的非零支。

**证明。** 由 $F(0,\lambda)=0$，沿着 $u$ 的线段积分就得到两个表示。$\widehat F$ 为 $C^{r-1}$。在 $(z,\lambda;s)=(0,0;0)$，方程成立，其对未知量的导数为
$$
(\zeta,\tau)\longmapsto A\zeta+\tau D_{u\lambda}F(0,0)[k],
\qquad \zeta\in E,\quad \tau\in\mathbb R.
\tag{6.6}
$$
若输出为零，应用 $\ell$ 得 $\beta\tau=0$，于是 $\tau=0$，再由 $A|_E$ 可逆得 $\zeta=0$。定义域与值域同维，所以 (6.6) 可逆。隐函数定理给出所述校正支；当 $s\ne0$ 时，校正解满足原方程且振幅为 $s$，由 (6.4) 的全部解描述知它就是非零支。

数值上，选择一个有符号的小振幅 $s$ 后，可从 $z=0$ 和 $\lambda=-(\gamma/\beta)s$ 启动校正，重建状态 $u=s(k+z)$。式 (6.5) 给出了小振幅下的连续表达，不要求在 $s=0$ 处实际除以零。这里证明的是方程的局部可解性和校正雅可比的可逆性，不是任意初值或任意精度的 Newton 迭代都能到达该支。

**例 6.4（找回被零支遮住的斜支）。** 取 $u=(x,y)$，
$$
F(x,y,\lambda)=(\lambda x-x^2+xy,\ -2y+x^2).
$$
在原点 $A=\operatorname{diag}(0,-2)$，可取 $k=(1,0)$，$\alpha$ 和 $\ell$ 分别读出状态和输出的第一分量。令 $s=x$，先解第二个方程得 $y=s^2/2$。于是 $g(s,\lambda)=s(\lambda-s+s^2/2)$，$\beta=1$、$\gamma=-1$，非零支为
$$
(x,y,\lambda)=(s,s^2/2,s-s^2/2).
$$
用切换方程时写成 $y=sz$（这里用 $z$ 表示余量的第二坐标），两条校正式是 $\lambda-s+sz=0$、$-2z+s=0$，在 $s=0$ 也能唯一给出 $z=\lambda=0$。原方程若只从 $x=y=0$ 继续，残差一直为零，却不会发现这条斜支。

## 习题

<div data-mb-exercise="ch06-ex01">

**练习 6.1（第一行不一定是剩下的方程）。** 对 $F(x,y,\lambda)=(2y+2\lambda x-3x^2,\ y-x^2)$，取振幅 $s=x$。求 $A,k,\ell$（使 $\ell(k)=1$），求 $\beta,\gamma$ 及全部小解。若只把第一行对 $x$ 求二阶偏导，得到的分支斜率为什么不对？

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2（参数没有横截时有两种相反的结果）。** 比较 $F_+(x,\lambda)=x(\lambda^2+x^2)$ 与 $F_-(x,\lambda)=x(\lambda^2-x^2)$。检查二者的一维核与 $\beta$，求出各自的全部局部零点，并说明为什么不能只从核的维数断定恰有一条非零分支。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3（平凡支跟着参数走）。** 对原方程 $F(x,\lambda)=(x-\lambda)(x-3\lambda)$，选 $x=\lambda$ 为已知支。令 $u=x-\lambda$，求新方程的 $\beta,\gamma$ 和非零分支；再比较原式中未经换坐标的 $F_{x\lambda}(0,0)$ 与新方程的 $\beta$。解释这个差别从哪里来。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4（几何上一维，不等于代数上单根）。** 对 $F(x,y,\lambda)=(y,\lambda x-x^2)$，求 $A,\ker A,\operatorname{ran}A$，指出为何无法选出既在值域上为零又满足 $\ell(k)=1$ 的 $\ell$。按本章方法取 $k=(1,0)$、$s=x$，验证切换方程的校正雅可比仍可逆，并写出非零支。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5（求第一个校正方向）。** 对命题 6.3 的校正支在 $s=0$ 求导，给出用 $A|_E$、$D_{u\lambda}F$ 和 $D_u^2F$ 计算 $\lambda'(0)$、$z'(0)$ 的方程。再用 $F(x,y,\lambda)=(x(\lambda-3x)+y,\ 3y+x^2-\lambda x)$、$s=x$ 验证所求方向，并核对解出的精确非零支。

</div>

[查看本章题解](SOLUTIONS.md)
