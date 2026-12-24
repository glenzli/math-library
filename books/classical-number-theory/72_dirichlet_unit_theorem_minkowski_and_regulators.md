# 第七十二章　Dirichlet 单位定理与调节子：用凸体逼近填满对数超平面

上章证明单位的加权对数像是离散子群，并且单位秩不超过 $r_1+r_2-1$。困难在于反向下界：必须说明这个离散格没有缺少任何独立方向。方法是利用 Minkowski 凸体定理在指定的一组嵌入大小限制内找到非零代数整数，然后将其对应的主理想限制在一个有限集合中，从中消去有限个固定偏移，得到真正的单位。最后，这个满秩格的协体积给出衡量单位群密度的数量——调节子（regulator）。

## 72.1 任意对数目标与 Minkowski 凸体

保持上一章记号：数域 $K$ 次数 $N=r_1+2r_2$，$s=r_1+r_2$，$\rho_i$ 是所选嵌入，$w_i$ 为权重一或二，$\mathcal H=\{t:\sum_i t_i=0\}$。定义 $\ell(\alpha)$ 如 (71.3)。

固定任意一个目标向量 $t=(t_1,\ldots,t_s)\in\mathcal H$，希望找到一个非零代数整数 $\alpha$，使其各嵌入的大小大致符合
$$
 |\rho_i(\alpha)|\approx e^{t_i/w_i}.
$$
取常数 $C>1$，令 $B_t$ 为 Minkowski 空间 $\mathbb R^{r_1}\times\mathbb C^{r_2}$ 中的集合，满足每个实坐标
$|x_i|\le C e^{t_i}$，每个复坐标满足
$|z_i|\le C e^{t_i/2}$（复坐标索引使用相应的 $t_i$）。这是实区间和复平面圆盘的直积，显然是关于原点对称的凸体。

其体积为
$$
 \begin{aligned}
 \operatorname{vol}(B_t)
 &=\prod_{\rho_i\text{实}}2C e^{t_i}
   \prod_{\rho_i\text{复}}\pi C^2 e^{t_i}\\
 &=2^{r_1}\pi^{r_2}C^N\exp\left(\sum_i t_i\right)
 =2^{r_1}\pi^{r_2}C^N.
 \end{aligned}
 \tag{72.1}
$$
体积恰不依赖 $t$，因为 $t$ 落在超平面中。虽然一个目标向量可能要求某些坐标很小、其他坐标很大，但凸体的总体积不会变化。

由 (71.1)，Minkowski 整数格的协体积为 $2^{-r_2}\sqrt{|D_K|}$，固定 $C$ 足够大，使
$$
 2^{r_1}\pi^{r_2}C^N>
    2^N\operatorname{covol}(\iota(\mathcal O_K)).
$$
根据[第二十三章](23_blichfeldt_minkowski_and_convex_body_lattice_points.md)的 Minkowski 凸体定理，对每个 $t\in\mathcal H$，$B_t$ 都含有一个非零整数格点 $\iota(\alpha_t)$。故找到 $\alpha_t\in\mathcal O_K\setminus\{0\}$，满足
$$
 \ell_i(\alpha_t)\le t_i+w_i\log C .
 \tag{72.2}
$$
同时由范数为非零整数和 (71.4)，
$$
 0\le\log|\operatorname{Norm}(\alpha_t)|
      =\sum_i\ell_i(\alpha_t)\le N\log C.
 \tag{72.3}
$$
特别 $\alpha_t$ 的范数绝对值介于一与 $C^N$ 之间，形成一个与 $t$ 无关的统一界。

(72.2) 给出了对数坐标的上界，也可从范数下界推得每个坐标的下界。对固定 $i$，利用 (72.2) 控制其他坐标，
$$
 \ell_i(\alpha_t)
 =\log|\operatorname{Norm}(\alpha_t)|-\sum_{j\ne i}\ell_j(\alpha_t)
 \ge-\sum_{j\ne i}(t_j+w_j\log C)
 =t_i-(N-w_i)\log C .
$$
所以
$$
 \boxed{t_i-(N-w_i)\log C
          \le\ell_i(\alpha_t)
          \le t_i+w_i\log C.}
 \tag{72.4}
$$
若忽略这里的下界，就还不能保证整数对数向量与目标的距离有统一控制。非零整数范数至少为一恰提供了这条缺失的限制。

## 72.2 有限理想集合中消去主理想

上节构造的 $\alpha_t$ 未必是单位。虽然其范数有限制，但可能是任意介于一与某个上界的整数。关键是这些整数只能产生有限多个不同主理想。

**引理。** 对每个正整数 $M$，整数环中指数不超过 $M$ 的非零整理想只有有限多个。

**证明。** 设 $A=\mathcal O_K$，若整理想 $\mathfrak a$ 的指数 $[A:\mathfrak a]=k\le M$，则有限加法群 $A/\mathfrak a$ 阶为 $k$，每个元素的阶都整除 $k$。所以对每个 $a\in A$，有 $ka\in\mathfrak a$，即 $kA\subseteq\mathfrak a$。因此 $\mathfrak a/kA$ 是有限群 $A/kA$ 的一个子群。对固定 $k$，该有限群只有有限多个子群，故可能的理想也只有有限多个（每个理想由相应子群的原像确定）。再对有限的 $k=1,\ldots,M$ 取并集，即证。证毕。

对于任一非零代数整数 $\alpha$，主理想 $\alpha A$ 的指数是 $|\operatorname{Norm}(\alpha)|$，因为它是整数格在乘以 $\alpha$ 的线性变换下的像，指数等于该整数矩阵行列式的绝对值；行列式正是域范数。由 (72.3)，所有主理想 $(\alpha_t)$ 落在指数不超过 $\lfloor C^N\rfloor$ 的有限集合中。仅从中保留主理想，并对每个主理想任选一个非零生成元 $\beta_j$，得到有限列表
$$
 \beta_1,\ldots,\beta_q\in A\setminus\{0\}.
$$
于是每个 $(\alpha_t)$ 都等于某个 $(\beta_j)$。等主理想的两个非零生成元之商必为单位：存在 $a,b\in A$ 使 $\alpha_t=a\beta_j$、$\beta_j=b\alpha_t$，于是 $ab=1$，故 $a=\alpha_t/\beta_j$ 是单位。令它为 $u_t$，便有
$$
 \ell(u_t)=\ell(\alpha_t)-\ell(\beta_j).
$$
由 (72.4)，$\ell(\alpha_t)-t$ 的各坐标统一有界；$\ell(\beta_j)$ 来自有限集合，因此也按绝对值统一有界。于是存在常数 $R$（只依赖数域与固定的选取），满足
$$
 \boxed{\text{对每个 }t\in\mathcal H,\ \text{存在 }u_t\in U_K
       \text{ 使 }\|\ell(u_t)-t\|_2\le R.}
 \tag{72.5}
$$
这正是满秩格需要的覆盖性质。构造中没有要求 Minkowski 体直接包含某个单位，而是允许一般非零整数，再通过有限主理想列表将其转化成单位。

## 72.3 Dirichlet 单位定理

**定理（Dirichlet 单位定理）。**
$$
 \boxed{U_K\simeq\mu(K)\times\mathbb Z^{r_1+r_2-1}.}
 \tag{72.6}
$$
等价地，单位对数格 $\Lambda_K=\ell(U_K)$ 是 $\mathcal H$ 中的满秩格，秩为 $r_1+r_2-1$。

**证明。** 上一章已经证明 $\Lambda_K$ 是其线性张成空间 $W$ 中的满格，且 $W\subseteq\mathcal H$。若 $W$ 为 $\mathcal H$ 的真子空间，则存在 $\mathcal H$ 中一个与 $W$ 正交的单位向量 $v$。对任意正整数 $n$，$t=nv$ 与 $W$ 的欧氏距离恰为 $n$。但是 (72.5) 保证存在 $\ell(u_t)\in\Lambda_K\subseteq W$，使得距离至多为固定常数 $R$，当 $n>R$ 时矛盾。于是 $W=\mathcal H$，所以 $\Lambda_K$ 满秩，秩为 $s-1$。

又由 (71.5)，$U_K/\mu(K)\simeq\Lambda_K\simeq\mathbb Z^{s-1}$。选取对数格的一组自由阿贝尔基 $\lambda_1,\ldots,\lambda_{s-1}$，分别取单位 $\epsilon_i$ 满足 $\ell(\epsilon_i)=\lambda_i$。对任何 $u\in U_K$，存在唯一整数 $m_i$ 使 $\ell(u)=\sum_i m_i\lambda_i$，所以 $u/\prod_i\epsilon_i^{m_i}$ 位于对数核，属于 $\mu(K)$。因基的整数线性无关性，这样的指数与单位根因子均唯一，故得到所述直积。证毕。

这里的一组 $\epsilon_i$ 称为基本单位。它们并不唯一：改变对数格的整数基，就会乘换基本单位；而每个基本单位还可以独立乘一个单位根。定理证明基本单位的存在与个数，没有直接提供一个快速找出它们的算法。

## 72.4 调节子与单位子群的指数

令 $r=s-1$，选取基本单位 $\epsilon_1,\ldots,\epsilon_r$，将对数向量排成 $s\times r$ 矩阵 $L$，第 $j$ 列为 $\ell(\epsilon_j)$。因为所有列和为零，且列秩为 $r$，删去任一行得到一个方阵。定义调节子
$$
 R_K=|\det L_{\widehat i}|,
 \tag{72.7}
$$
其中 $L_{\widehat i}$ 是删去第 $i$ 行得到的矩阵。当 $r=0$ 时空行列式定义为一，故 $R_K=1$。

该定义不依赖删去哪一行。事实上由列和零，任意一行等于其余行的负和。比较两个删行子式，把一个行用其他行线性组合替换展开，除缺失行对应的项外，其余项均因出现重复行而为零，所以两子式至多相差符号。另一方面，更换基本单位只会把对数基乘上一个整数可逆矩阵 $T\in\operatorname{GL}_r(\mathbb Z)$；因为 $\det T=\pm1$，绝对行列式不变。因此 $R_K$ 为数域的不变量，而且 $R_K>0$（秩为 $r$）。

在超平面 $\mathcal H$ 采用标准欧氏测度，对数格的协体积是 $\sqrt{\det(L^\mathsf TL)}$。根据 Cauchy–Binet 公式，
$$
 \det(L^\mathsf TL)=\sum_{i=1}^s(\det L_{\widehat i})^2=s R_K^2 .
$$
所以
$$
 \boxed{\operatorname{covol}_{\mathcal H}(\Lambda_K)
       =\sqrt{s}\,R_K.}
 \tag{72.8}
$$
这解释了调节子与直接取超平面欧氏体积的差别：在此加权对数坐标约定下，两者相差 $\sqrt s$，不能机械混用。

若选出的独立单位 $u_1,\ldots,u_r$ 还没有生成整个自由部分，记它们的对数格为 $\Gamma\subseteq\Lambda_K$，且其秩为 $r$。由于 $\Gamma$ 在相同空间内满秩，指数 $[\Lambda_K:\Gamma]$ 有限。按 (72.7) 对该组单位计算一个行列式 $R_\Gamma$，则
$$
 \boxed{R_\Gamma=[\Lambda_K:\Gamma]R_K.}
 \tag{72.9}
$$
证明只需将这些对数向量在基本格基中展开，得到一个整数满秩矩阵 $T$；其格指数等于 $|\det T|$，且删行子式也恰乘上 $\det T$。所以找到 $r$ 个独立单位只能给出调节子的一个整数倍，必须进一步控制这个指数才能得到真实调节子。这正如找到一个幂基不自动意味着找到整个整数环的整基。

## 72.5 实二次域的例子

取 $K=\mathbb Q(\sqrt2)$，单位秩为一。$u=1+\sqrt2>1$，其另一个嵌入的绝对值为 $u^{-1}$。现在可验证它就是基本单位：假设存在单位 $v$ 在当前实嵌入中满足 $1<v<u$。由于单位范数为 $\pm1$，另一个嵌入 $v'$ 等于 $\pm1/v$。写 $v=a+b\sqrt2$（整数环为 $\mathbb Z[\sqrt2]$），则
$$
 |b|=\frac{|v-v'|}{2\sqrt2}
     \le\frac{v+1/v}{2\sqrt2}<1.
$$
最后一个严格不等式因为 $v>1$ 时函数 $x+1/x$ 递增，而 $u+u^{-1}=2\sqrt2$。故 $b=0$，$v$ 是有理整数单位，只可能为正负一，与 $v>1$ 矛盾。

任何对数格的正生成元均对应某个在当前实嵌入中绝对值大于一的单位，必要时乘负一即可使其为正。由于没有位于一和 $u$ 之间的单位，$u$ 对数必须是单位格中最小正值。因此
$$
 U_K=\{\pm(1+\sqrt2)^k:k\in\mathbb Z\},\qquad
 R_K=\log(1+\sqrt2).
$$
若改用单位 $u^2$（范数正一），得到的单位子格指数为二，其计算行列式为 $2\log(1+\sqrt2)$，而非数域本身的调节子。这个简单例子揭示了后续研究各类特殊单位子群时，除了单位独立性外还必须掌握的指数问题。

## 习题

<div data-mb-exercise="ch72-ex01">

某数域具有 $r_1=2,r_2=2$，求 $N,s$ 及单位秩。说明其目标对数向量满足什么方程。

</div>

<div data-mb-exercise="ch72-ex02">

设数域次数 $N=4$，对应一个复坐标权重 $w_i=2$，选择 $C=3$。由 (72.4) 求该坐标的上下偏差界，并给出 $\alpha_t$ 的范数绝对值上界。

</div>

<div data-mb-exercise="ch72-ex03">

说明数域整数环中指数恰为五的整理想为何只有有限多个；如果两个非零代数整数生成同一理想，证明其商是单位。

</div>

<div data-mb-exercise="ch72-ex04">

一个单位秩为二的数域，其基本单位对数矩阵为
$$
 L=\begin{pmatrix}a&b\\c&d\\-a-c&-b-d\end{pmatrix}
$$
且 $ad-bc\ne0$。计算调节子及欧氏格协体积；若把基本单位改为 $\epsilon_1^2\epsilon_2,\epsilon_2^3$，求所得子格指数与相应行列式绝对值。

</div>

<div data-mb-exercise="ch72-ex05">

证明若 $K$ 为虚二次域，则 $R_K=1$，而 $K=\mathbb Q(\sqrt2)$ 的调节子为 $\log(1+\sqrt2)$。若只允许在当前实嵌入为正且范数为一的单位，求其子格指数。

</div>
