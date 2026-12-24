# 第五十三章　A₂ 玻色化的积分：最高基元、模特征与两个群状不变量

有限维 Hopf 代数的左、右积分各是一条线，但它们不一定相同。对于第 51 章的 A₂ 型 Nichols 代数玻色化，通过观察截断 PBW 基的最高次数元素，可以显式写出原代数的两个积分；通过观察余乘中一端的最高次数，也可以写出对偶代数的两个积分泛函。这些计算进一步揭示原代数和对偶代数各自的幺模性，并给出控制左右积分差异的群状元。

## 53.1 最高 PBW 单项式及其群特征

固定特征零域 $k$、原始 $N$ 次单位根 $q\in k^\times$（$N\ge2$），设 $M\ge1$。继续使用第 51 章的**未提升**截断玻色化
$$
 H=R_N\#kG,\qquad G=\langle g,h\rangle
 \cong C_{MN}\times C_{MN}.
$$
其正规基为 $X^aZ^bY^c g^i h^j$，其中 $0\le a,b,c<N$，$0\le i,j<MN$，总次数为 $a+2b+c$。记
$$
 T=X^{N-1}Z^{N-1}Y^{N-1},\qquad D=4(N-1).
$$
$T$ 是 $R_N$ 的唯一最高次数基元，总次数 $D$。在 $H$ 中最高次数部分为 $T kG$。由于不存在更高总次数的非零分量，任何正次数齐次元乘 $T$ 的左、右乘积均为零；特别地
$$
 XT=YT=TX=TY=0.
$$
这里使用的是截断代数的真正总次数分次，而不是第 52 章非齐次提升的过滤。对提升代数不能直接从最高过滤次数推出这些乘积为零。

群作用由 $gX=qXg,gY=Yg,gZ=qZg$，以及 $hX=q^{-1}Xh,hY=qYh,hZ=Zh$ 给出。所以
$$
 gT=q^{2(N-1)}Tg=q^{-2}Tg,\qquad hT=Th.
$$
定义群特征标 $\theta:G\to k^\times$ 为
$$
 \theta(g)=q^{-2},\qquad \theta(h)=1.
 \tag{53.1}
$$
那么 $aT=\theta(a)Ta$ 对每个 $a\in G$ 成立。同时从群分次看，$T$ 的群次数为
$$
 \Gamma=g^{2(N-1)}h^{2(N-1)}\in G.
 \tag{53.2}
$$
这两个数据不可混同：$\theta$ 是 $G$ 的一维特征标，$\Gamma$ 是一个群元素。前者控制原代数中积分的左右乘法差异，后者将控制对偶积分的两个槽位。

## 53.2 原代数的左右积分

采用第十五章的定义：$\Lambda_\ell$ 为左积分若每个 $a\in H$ 满足 $a\Lambda_\ell=\varepsilon(a)\Lambda_\ell$，$\Lambda_r$ 为右积分若 $\Lambda_r a=\varepsilon(a)\Lambda_r$。定义
$$
 \boxed{\Lambda_\ell=T\sum_{a\in G}\theta(a)a,
        \qquad \Lambda_r=T\sum_{a\in G}a.}
 \tag{53.3}
$$
这两个元素均非零，因为 $Ta$ 构成最高次数部分的一组线性基，且系数均非零。

**命题。** (53.3) 分别是左、右积分，并各自生成相应的一维积分线。

**证明。** 对左积分，任取 $b\in G$，
$$
 b\Lambda_\ell
 =\theta(b)T\sum_a\theta(a)ba
 =T\sum_{c\in G}\theta(c)c=\Lambda_\ell,
$$
其中令 $c=ba$，并利用 $\theta(b)\theta(a)=\theta(c)$。而 $X\Lambda_\ell=Y\Lambda_\ell=0$ 来自 $XT=YT=0$，与余单位在 $X,Y$ 上为零相符。因为 $X,Y,g,h$ 生成整个代数（$Z=XY-YX$），关系对所有元素乘法、线性延拓后成立，故为左积分。

对右积分，任意 $b\in G$ 右乘只重排群元素和，所以 $\Lambda_r b=\Lambda_r$。右乘 $X$ 时，各群元先作用于 $X$ 产生标量，再把 $X$ 移到 $T$ 后，利用 $TX=0$，所有项均零；对 $Y$ 同理。故是右积分。有限维 Hopf 代数的左右积分线均为一维（第十五章已证明），所以两非零元素分别生成积分线。证毕。

对于左积分右乘群元 $b$，计算
$$
 \Lambda_\ell b=T\sum_a\theta(a)ab
 =\theta(b)^{-1}\Lambda_\ell.
$$
且 $\Lambda_\ell X=\Lambda_\ell Y=0$。因此定义 $\alpha:H\to k$ 为
$$
 \alpha(g)=q^2,\quad\alpha(h)=1,\quad
 \alpha(X)=\alpha(Y)=\alpha(Z)=0,
 \tag{53.4}
$$
即先取群代数商，再施加特征标 $\theta^{-1}$，得到一个含幺代数同态，满足
$$
 \Lambda_\ell a=\alpha(a)\Lambda_\ell\qquad(a\in H).
$$
在有限维对偶 Hopf 代数 $H^*$ 中，含幺代数同态恰是群状元，因此 $\alpha$ 是由左积分右乘读出的模特征（distinguished character，方向由上式明确规定）。

如果 $H$ 左右积分线相同，则 $\Lambda_\ell$ 同时为右积分，从而 $\alpha=\varepsilon$；反向也成立。由 (53.4)，这一条件恰为 $q^2=1$。由于 $q$ 的阶是 $N\ge2$，
$$
 \boxed{H\text{ 幺模}\quad\Longleftrightarrow\quad N=2.}
 \tag{53.5}
$$
这里的幺模性指左右积分线相同，并不等同于半单性。事实上 $D>0$，(53.3) 的余单位为零，Hopf 代数 Maschke 定理（第十六章）说明 $H$ 在任何 $N\ge2$ 时都不是半单代数。

## 53.3 对偶代数的积分泛函

有限维 $H$ 的对偶 Hopf 代数 $H^*$ 以卷积为乘法，余单位为 $f\mapsto f(1)$。依第十五章，$\lambda$ 是 $H^*$ 的左积分，恰当且仅当
$$
 (\operatorname{id}\otimes\lambda)\Delta(u)=\lambda(u)1
 \quad(u\in H);
$$
右积分则为 $(\lambda\otimes\operatorname{id})\Delta(u)=\lambda(u)1$。这里两个槽的位置固定，不能交换使用。

记 $\Gamma$ 为 (53.2) 的最高基元群次数。定义两个泛函，在标准 PBW 群基上指定
$$
 \boxed{
 \lambda_\ell(Ta)=\begin{cases}1,&a=\Gamma^{-1},\\0,&a\ne\Gamma^{-1},\end{cases}
 \qquad
 \lambda_r(Ta)=\begin{cases}1,&a=1,\\0,&a\ne1,\end{cases}
 }
 \tag{53.6}
$$
而在所有总次数小于 $D$ 的基元上，两泛函均取零。

**命题。** $\lambda_\ell,\lambda_r$ 分别为 $H^*$ 的非零左、右积分，因而生成两积分线。

**证明。** 对总次数小于 $D$ 的元素，余乘两个槽的次数均小于 $D$，故任一槽施加任一泛函皆为零，与积分方程的右边相同。只需检查最高基元 $Ta$。在 $\Delta_R(T)$ 中，右槽次数为 $D$ 的项只能是 $1\otimes T$；左槽次数为 $D$ 的项只能是 $T\otimes1$。这些项的系数恰为一，因为余单位等式在次数零分量上强制该系数。其余项的两槽次数均严格小于 $D$。使用玻色化公式，
$$
 \Delta_H(Ta)=Ta\otimes a+\Gamma a\otimes Ta+
       \sum_{0<i<D}W_{i,D-i},
 \tag{53.7}
$$
末和各槽次数均小于 $D$。于是
$$
 (\operatorname{id}\otimes\lambda_\ell)\Delta_H(Ta)
   =\Gamma a\,\lambda_\ell(Ta)
   =\lambda_\ell(Ta)1
$$
（唯一非零情形 $a=\Gamma^{-1}$）。同样
$$
 (\lambda_r\otimes\operatorname{id})\Delta_H(Ta)
   =\lambda_r(Ta)a=\lambda_r(Ta)1.
$$
所以两积分条件成立。非零性由定义立即得到，积分线一维来自第十五章。证毕。

这些泛函不需要完整计算最高基元的全部余乘；分次与余单位已经确定了最高端槽，足以读出积分方程。这是分次结构在实际计算有限 Hopf 代数不变量时的一个重要优势。

## 53.4 对偶的模群状元及幺模性

将右积分泛函 $\lambda_r$ 放在另一个槽，使用 (53.7) 得
$$
 (\operatorname{id}\otimes\lambda_r)\Delta_H(Ta)
 =\Gamma a\,\lambda_r(Ta)
 =\Gamma\lambda_r(Ta).
$$
在较低次数上两边均为零，所以对全部 $u\in H$ 得到
$$
 \boxed{(\operatorname{id}\otimes\lambda_r)\Delta_H(u)
        =\lambda_r(u)\Gamma.}
 \tag{53.8}
$$
这将群状元 $\Gamma$ 特征化为右积分泛函在另一槽时出现的 distinguished group-like；若改用左积分泛函，另一槽公式给 $\Gamma^{-1}$。我们直接给出这两条公式来固定方向，不依赖各文献可能相反的命名约定。

对偶代数 $H^*$ 幺模当且仅当 $\lambda_r$ 也是左积分，按 (53.8) 等价于 $\Gamma=1$。根据 (53.2)，$g,h$ 均有阶 $MN$，且生成独立的两个循环因子，故 $\Gamma=1$ 当且仅当 $MN\mid 2(N-1)$。如果 $M\ge2$，则 $MN\ge2N>2(N-1)$，不能整除这个正整数；若 $M=1$，条件为 $N\mid2$，因 $N\ge2$，只可能 $N=2$。因此
$$
 \boxed{H^*\text{ 幺模}\quad\Longleftrightarrow\quad N=2, M=1.}
 \tag{53.9}
$$
对比 (53.5)，当 $N=2,M>1$ 时，$H$ 本身幺模而对偶不幺模。可见有限维 Hopf 代数与其对偶的幺模性并不自动一致。

## 53.5 最高基元上的归一化与反极

从 (53.3)、(53.6) 立刻得到
$$
 \lambda_r(\Lambda_\ell)=1,\qquad
 \lambda_\ell(\Lambda_r)=1.
$$
因为第一式只读取群元一的系数，其 $\theta(1)=1$；第二式只读取群元 $\Gamma^{-1}$ 的系数，该系数恰为一。这给出了自然的配对归一化。另一方面 $\varepsilon(\Lambda_\ell)=\varepsilon(\Lambda_r)=0$、$\lambda_\ell(1)=\lambda_r(1)=0$（最高总次数 $D>0$），所以这种归一化不等于半单意义下余单位取一。

反极平方也能由生成元算出。使用上一章反极关系，
$$
 S^2(X)=g^{-1}Xg=q^{-1}X,\quad
 S^2(Y)=h^{-1}Yh=q^{-1}Y,\quad
 S^2(Z)=q^{-2}Z,
$$
最后一个等式由 $Z=XY-YX$ 以及 $S^2$ 保持乘法得到；群元被 $S^2$ 固定。在群中取 $p=g^{-2}h^{-1}$，则按 (51.3) 它共轭作用到 $X$ 的因子为 $q^{-2}q=q^{-1}$，作用到 $Y$ 的因子为 $q^{-1}$，群元由于交换也被固定。因此
$$
 \boxed{S^2=\operatorname{Ad}_{g^{-2}h^{-1}}.}
 \tag{53.10}
$$
这给出了一个显式的群状实施元。$S^2$ 作为线性代数自同构的阶恰为 $N$，因为其对非零 $X$ 的倍数 $q^{-1}$ 阶为 $N$，而作用于每个生成元的 $N$ 次幂都为恒等。原反极的阶进一步为 $2N$：若记其有限阶为 $d$，由 $S^{2N}=\operatorname{id}$ 以及 $S^2$ 的阶为 $N$ 得 $d/\gcd(d,2)=N$。若 $N$ 为偶数，则只可能 $d=2N$；若 $N$ 为奇数，$d$ 还可能为奇数 $N$，但 $S$ 在阶 $MN\ge3$ 的群元 $g$ 上作用为取逆，该作用具有阶二，因此 $d$ 必为偶数，仍为 $2N$。

## 习题

<div data-mb-exercise="ch53-ex01">

令 $N=3,M=1$，计算顶次基元 $T$ 的总次数、群次数 $\Gamma$、群作用特征标 $\theta(g),\theta(h)$，并写出一个左积分与一个右积分的表达式。

</div>

<div data-mb-exercise="ch53-ex02">

在 $N=2,M=2$ 的玻色化中，分别判断 $H$ 和 $H^*$ 是否幺模。求 $\Gamma$，并给出 $\lambda_\ell,\lambda_r$ 的唯一非零最高 PBW 基元。

</div>

<div data-mb-exercise="ch53-ex03">

证明对于上述积分归一化 $\lambda_r(\Lambda_\ell)=\lambda_\ell(\Lambda_r)=1$，并说明为何这不意味着 $H$ 半单。

</div>

<div data-mb-exercise="ch53-ex04">

用 (53.7) 直接计算 $(\lambda_\ell\otimes\operatorname{id})\Delta(Ta)$，推出左积分泛函在另一槽给出的群状元是 $\Gamma^{-1}$。

</div>

<div data-mb-exercise="ch53-ex05">

令 $N=4,M=1$，求 $S^2$ 在三个根元与两个群生成元上的作用，给出一个群状实施元，并求反极的阶。

</div>
