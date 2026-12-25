# 第二十九章　相对熵之外的平方函数熵：两点与乘积图上的 Gross 对数 Sobolev 不等式

第二十七、二十八章研究了可逆图扩散的相对熵耗散，以及它怎样在乘积坐标之间张量化。本章使用同一个熵函数，但对任意函数的平方取熵，并与图上的二次 Dirichlet 能量比较。这是通常称为 Gross 对数 Sobolev 不等式的另一个结构。它与前两章的修正对数 Sobolev 不等式有联系，但不是同一条不等式。我们将完整证明对称两点模型的锐常数以及一般有限乘积的锐常数，并为下一章建立扩散半群从低阶范数到高阶范数的超收缩准备基础。

## 29.1　平方熵和二次能量的定义

设有限连通无向图的平衡概率为 $\pi_i>0$，$\sum_i\pi_i=1$，每条无向边的导通系数 $c_{ij}=c_{ji}>0$。对实函数 $f,g$ 定义
$$
 \mathcal E_\pi(f,g)=
 \sum_{\{i,j\}\in E}c_{ij}(f_i-f_j)(g_i-g_j),
 \qquad \mathcal E_\pi(f)=\mathcal E_\pi(f,f).
 \tag{29.1}
$$
边每条只计一次。其可逆生成元为 $(Lf)_i=\pi_i^{-1}\sum_{j\sim i}c_{ij}(f_j-f_i)$。按边配对可得 $\mathcal E_\pi(f,g)=-\sum_i\pi_i f_i(Lg)_i$，这给与前面耗散章节一致的归一化尺度。

用 (28.1) 的定义记
$$
 \operatorname{Ent}_\pi(f^2)=
 \mathbb E_\pi[f^2\log f^2]
     -(\mathbb E_\pi f^2)\log(\mathbb E_\pi f^2).
 \tag{29.2}
$$
仍约定 $0\log0=0$，所以任意实函数（含零值或负值）均可使用。若 $f$ 非零，与其平方同缩放的概率密度是 $f^2/\mathbb E_\pi f^2$；归一化熵恰为 (29.2) 除以 $\mathbb E_\pi f^2$。我们研究的最佳常数采用如下约定：
$$
 C_{\rm LS}=\sup_{\mathcal E_\pi(f)>0}
 \frac{\operatorname{Ent}_\pi(f^2)}{\mathcal E_\pi(f)} .
 \tag{29.3}
$$
若图含至少两个顶点，此集合非空；连接性保证零能量函数是常值，且其平方熵为零。对 $t\ne0$，分子分母在 $f\mapsto tf$ 下均乘 $t^2$。这不是第二十七章中以 $(r_i-r_j)(\log r_i-\log r_j)$ 为边耗散、用概率密度 $r$ 求的最优衰减率。两种常数甚至具有互为倒数的时间量纲约定。

## 29.2　对称两点模型的锐平方熵界

取两个点 $\{-1,1\}$、平衡权各 $1/2$、边系数 $c>0$。令生成元写成
$$
 (Lf)(x)=r[f(-x)-f(x)],\qquad r=2c>0.
$$
相应谱隙为 $2r=4c$，二次能量为 $\mathcal E(f)=c(f(1)-f(-1))^2$。

**定理 29.1（对称两点的锐对数 Sobolev 常数）。** 对任意实数 $a,b$，
$$
 \operatorname{Ent}_{(1/2,1/2)}((a^2,b^2))
 \le\frac12(a-b)^2,
 \tag{29.4}
$$
右侧的系数 $1/2$ 不可进一步减小。因此 $C_{\rm LS}=1/(2c)=1/r$，亦等于谱隙倒数的两倍 $2/(2r)$。

**证明。** 左边只依赖 $|a|,|b|$，而 $(|a|-|b|)^2\le(a-b)^2$，所以只需证明非负情形。全零时显然。由平方齐次性归一化为 $(a^2+b^2)/2=1$，写 $a^2=1+x,b^2=1-x$，其中 $-1\le x\le1$。两边皆偶函数，只需 $0\le x\le1$。左边为
$$
 H(x)=\tfrac12[(1+x)\log(1+x)+(1-x)\log(1-x)],
$$
右边为 $1-\sqrt{1-x^2}$。对 $0\le x<1$，
$$
 H'(x)=\tfrac12\log\frac{1+x}{1-x},\qquad
 (1-\sqrt{1-x^2})'=\frac{x}{\sqrt{1-x^2}}.
$$
第二个导数对 $x$ 的变化率为 $(1-x^2)^{-3/2}$，而第一个导数的变化率为 $(1-x^2)^{-1}$。前者不小于后者且在 $x>0$ 时严格大于。二者都在零取零，因此先积分得到导数次序，再积分得到 $H(x)\le1-\sqrt{1-x^2}$，非零内部点严格。由连续性延拓到 $x=1$；再返回原尺度得 (29.4)。

为证常数锐，令 $a=\sqrt{1+x},b=\sqrt{1-x}$、$x\to0$ 且非零。Taylor 展开给
$$
 H(x)=x^2/2+O(x^4),\quad
 (a-b)^2=2(1-\sqrt{1-x^2})=x^2+O(x^4).
$$
两者比值趋 $1/2$，故任何更小系数都失败。除以边系数 $c$ 即得 $C_{\rm LS}=1/(2c)=1/r$。证毕。

常值函数取等，但不用于非零能量的商；锐常数由接近非零常值的微扰序列逼近。此点和前面两点的修正对数 Sobolev 锐常数的取极限形式相似，但证明使用不同的函数不等式。

## 29.3　一般图中谱隙给锐常数的必要下界

对一般有限连通图，定义谱隙
$$
 \lambda_1=\inf_{\mathbb E_\pi g=0,\ \mathbb E_\pi g^2>0}
        \frac{\mathcal E_\pi(g)}{\mathbb E_\pi g^2}>0.
$$

**定理 29.2（局部二阶给必要下界）。** 若 $\operatorname{Ent}_\pi(f^2)\le C\mathcal E_\pi(f)$ 对所有实 $f$ 成立，则 $C\ge2/\lambda_1$。

**证明。** 固定零均值实函数 $g$，令 $f_\varepsilon=1+\varepsilon g$。对足够小实数 $\varepsilon$，所有条目正。由 $\mathbb E g=0$，
$\mathbb E f_\varepsilon^2=1+\varepsilon^2\mathbb E g^2$。对于 $v$ 接近零，有 $(1+v)\log(1+v)=v+v^2/2+O(v^3)$。取 $v=2\varepsilon g+\varepsilon^2g^2$ 并对有限空间平均，得第一项
$\mathbb E f_\varepsilon^2\log f_\varepsilon^2=3\varepsilon^2\mathbb E g^2+O(\varepsilon^3)$；而平均值的对数项为 $\varepsilon^2\mathbb E g^2+O(\varepsilon^4)$。相减
$$
 \operatorname{Ent}_\pi(f_\varepsilon^2)
 =2\varepsilon^2\mathbb E_\pi g^2+O(\varepsilon^3),
 \qquad
 \mathcal E_\pi(f_\varepsilon)=\varepsilon^2\mathcal E_\pi(g).
$$
代入不等式、除以 $\varepsilon^2$ 并取极限，得 $2\mathbb E g^2\le C\mathcal E_\pi(g)$。对零均值非零 $g$ 取比值的上确界，得到 $C\ge2/\lambda_1$。证毕。

这是必要下界，不是普遍充分上界。与定理29.1的区别在于，那里的精确全局标量不等式多给了另一方向的估计。一般图上可能需要研究远离常值的函数才能找出真正的最优常数。

## 29.4　一般有限乘积的锐常数张量化

令 $m$ 个有限连通因子图的乘积概率为 $\Pi=\bigotimes_{k=1}^m\pi^{(k)}$，乘积图的边系数按 (28.6) 构造。若各坐标生成元另乘速率 $v_k>0$，则
$$
 \mathcal E_\Pi(f)=
 \sum_{k=1}^m v_k\,
 \mathbb E_{\Pi_{-k}}\mathcal E_{\pi^{(k)}}(f(\,\cdot\,,x_{-k})).
 \tag{29.5}
$$
由每条无向边恰属于一个坐标及边系数定义直接得到。

**定理 29.3（平方熵的锐张量化）。** 假设每个因子至少两个顶点且有有限锐常数 $C_k$（按 (29.3) 定义），则乘积图的锐常数为
$$
 C_\Pi=\max_{1\le k\le m}\frac{C_k}{v_k}.
 \tag{29.6}
$$

**证明。** 第二十八章熵张量化 (28.5) 已证明对正函数成立；由于有限维中 $u\log u$ 连续延拓至零，将非负函数加常数 $\varepsilon>0$ 再取 $\varepsilon\downarrow0$，可扩展到非负函数。故应用它于 $f^2$（即使 $f$ 有负条目），
$$
 \operatorname{Ent}_\Pi(f^2)
 \le\sum_k\mathbb E_{\Pi_{-k}}
    \operatorname{Ent}_{\pi^{(k)}}(f(\,\cdot\,,x_{-k})^2)
 \le\sum_k C_k\mathbb E_{\Pi_{-k}}\mathcal E_{\pi^{(k)}}(f).
$$
第二步使用各因子平方熵不等式，包括能量为零的常值切片。再由 (29.5) 得右侧 $\le(\max_k C_k/v_k)\mathcal E_\Pi(f)$，所以给乘积常数上界。

反过来，任取一个坐标 $k$，取仅依赖此坐标的非恒定函数 $f(x)=g(x_k)$。其乘积平方熵等于 $\operatorname{Ent}_{\pi^{(k)}}(g^2)$，且能量为 $v_k\mathcal E_{\pi^{(k)}}(g)$。对这些函数求比值上确界得 $C_\Pi\ge C_k/v_k$；对每个 $k$ 成立，给等号。证毕。

特别地，均匀 Boolean 立方体 $\{-1,1\}^m$ 的每坐标翻转率为 $r_k>0$ 时，每个因子锐常数 $1/r_k$，所以乘积锐常数为 $1/\min_k r_k$，不含维数 $m$。下一章将在这个乘积模型上把锐平方熵界转化为锐范数超收缩率。

## 习题

<div data-mb-exercise="ch29-ex01">

**29.1　一个两点边界值。** 取 $a=0,b=1$，计算 (29.4) 左右两侧，并核对不等式是否严格。

</div>

<div data-mb-exercise="ch29-ex02">

**29.2　符号对最优比值的影响。** 证明对任意实图函数 $f$，平方熵对 $f\mapsto|f|$ 不变，而二次能量不增加。说明求 (29.3) 时为何可限制为非负函数，并处理 $|f|$ 为常值的情形。

</div>

<div data-mb-exercise="ch29-ex03">

**29.3　两点翻转的常数标度。** 若边系数 $c=3/2$、平衡权各半，求翻转率 $r$、谱隙和平方熵锐常数 $C_{\rm LS}$。改为全部边系数乘二时，这三个量各怎样改变？

</div>

<div data-mb-exercise="ch29-ex04">

**29.4　不等速率的乘积。** 均匀三维立方体的坐标翻转率分别为 $1,4,9$。求平方熵锐常数，并给出一族只依赖某个坐标的函数，使比值逼近该锐常数。

</div>

<div data-mb-exercise="ch29-ex05">

**29.5　对角单点集中。** 在 $m\ge1$ 维等速率 $r$ 的均匀立方体上，取 $f=\mathbf1_{\{x=x_0\}}$。直接计算平方熵、二次能量与比值，并和锐常数比较。

</div>

[查看本章题解](SOLUTIONS.md#第二十九章)
