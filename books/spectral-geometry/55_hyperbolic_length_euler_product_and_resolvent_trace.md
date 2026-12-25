# 第五十五章　闭测地线的长度乘积怎样把三维双曲热迹变为预解算子迹

上一章的双曲三维热迹恒等式包含全部非平凡共轭类贡献。每个共轭类是某条原始定向闭测地线的整数次绕行，因此可以像组织素数幂那样，把长度和转角重新组织成一个乘积。本章在绝对收敛半平面内构造该乘积，直接证明其对数导数与谱的预解算子差迹的联系。这个转换的重要之处在于把热参数的 Gaussian 长度依赖换成普通指数长度依赖，从而可以针对同一个乘积分别读取短测地线和高频谱的影响。

## 55.1 轴长与旋转因子的编码

令 $M=\Gamma\backslash\mathbb H^3$ 为紧连通定向双曲三维流形，$\Gamma$ 作用自由。沿用第五十四章中的 $\ell_\gamma$、原始长度 $\ell_{\gamma,0}$ 与角 $\alpha_\gamma$，记

$$
 D_\gamma=\cosh\ell_\gamma-\cos\alpha_\gamma,\qquad
 c_\gamma=\frac{\ell_{\gamma,0}}{2D_\gamma}.
$$

设 $\mathcal P$ 为原始非平凡群共轭类集合，其中原始是指不是其他元素的正整数次幂（次数至少二）。按照中央化子的循环群结构，每个非平凡共轭类恰好由唯一的原始类 $P$ 和 $m\ge1$ 表为 $[P^m]$。此处不合并 $P$ 与逆类；所有公式均采用第五十四章的定向共轭类约定。若两者取同一长度 $\ell_P$，转角均以模 $2\pi$ 理解。对幂，

$$
 \ell_{P^m}=m\ell_P,\qquad
 \ell_{P^m,0}=\ell_P,\qquad
 \cos\alpha_{P^m}=\cos(m\alpha_P).
$$

决定乘积基本因子的恒等式是

$$
 (1-e^{-\ell+i\alpha})(1-e^{-\ell-i\alpha})
 =1-2e^{-\ell}\cos\alpha+e^{-2\ell}
 =2e^{-\ell}(\cosh\ell-\cos\alpha).
 \tag{55.1}
$$

故描述旋转的数据不能仅从指数 $e^{-\ell}$ 读出，还要保留两个共轭相位。

## 55.2 长度 Euler 乘积及收敛性

定义 Selberg 型长度乘积（按本书的定向共轭类规范）

$$
 Z_M(s)=\prod_{P\in\mathcal P}\prod_{j,k\ge0}
   (1-e^{-(s+j+k)\ell_P}e^{i(j-k)\alpha_P}),\qquad
   \operatorname{Re}s>2 .
 \tag{55.2}
$$

这个复变量乘积需要先证明收敛。由上一章的轨道计数，长度不大于 $R$ 的共轭类数为 $O(e^{2R})$：将每条轴的一点移入固定紧域，则相应群元素对固定基点的位移不大于 $R$ 加一个统一常数；所有这类群元素数目由双曲球的指数体积界控制。此外存在统一正最短长度 $L$。

设 $\sigma=\operatorname{Re}s$，则每个固定 $P$ 对应的绝对值和

$$
 \sum_{j,k\ge0}e^{-(\sigma+j+k)\ell_P}
 =\frac{e^{-\sigma\ell_P}}{(1-e^{-\ell_P})^2}
 \le\frac{e^{-\sigma\ell_P}}{(1-e^{-L})^2}.
$$

按单位长度间隔求和，右端在 $\sigma>2$ 时绝对且局部一致收敛。因此乘积可用每项的幂级数对数定义 $\log Z_M$（所有指数模均小于一），在该半平面内全纯且 $Z_M$ 不为零。在实数 $s>2$ 时，$j,k$ 与 $k,j$ 配成正实数因子，$j=k$ 时单项也为正，所以 $Z_M(s)>0$，上述对数就是实对数。

展开 $\log(1-z)=-\sum_{m\ge1}z^m/m$，对 $j,k$ 作两个几何级数求和，得

$$
 \log Z_M(s)=
 -\sum_{P\in\mathcal P}\sum_{m\ge1}
    \frac{e^{-sm\ell_P}}
     {m(1-e^{-m\ell_P+im\alpha_P})(1-e^{-m\ell_P-im\alpha_P})}.
$$

令 $\gamma=P^m$，运用 (55.1)，整理为

$$
 \boxed{\log Z_M(s)
       =-\sum_{[\gamma]\ne[1]}\frac{c_\gamma}{\ell_\gamma}
                            e^{-(s-1)\ell_\gamma}.}
 \tag{55.3}
$$

逐项求导得到

$$
 \boxed{\frac{Z_M'(s)}{Z_M(s)}=
       \sum_{[\gamma]\ne[1]}c_\gamma e^{-(s-1)\ell_\gamma}.}
 \tag{55.4}
$$

事实上在任意更小闭半平面 $\sigma\ge2+\epsilon$，$c_\gamma\le C\ell_\gamma e^{-\ell_\gamma}$（因 $\ell_\gamma\ge L$）；求导仅增加长度的多项式因子，故仍一致绝对收敛。这两个式子说明上一章从 Laplace 谱恢复的各长度总权，足以确定收敛域内的整个乘积，即使单条闭测地线的扭转角还未确定。

## 55.3 从热迹到预解算子差

置 $A=-\Delta_M\ge0$，采用非负谱 $\lambda_j$。对实数 $s>2$，设

$$
 a=s-1>1,\qquad A_s=A+s(s-2)=A+a^2-1.
$$

对另一个参数 $r>2$ 记 $b=r-1$，$A_r=A+b^2-1$。一阶预解算子 $A_s^{-1}$ 在三维不是迹类，但其差由 Weyl 律 $\lambda_j\asymp j^{2/3}$ 知为迹类：高频时特征值差

$$
 \frac1{\lambda_j+a^2-1}-\frac1{\lambda_j+b^2-1}
 =\frac{b^2-a^2}{(\lambda_j+a^2-1)(\lambda_j+b^2-1)}
$$

的绝对值为 $O(j^{-4/3})$。因此其迹可由热半群积分求出：

$$
 \operatorname{Tr}(A_s^{-1}-A_r^{-1})
 =\int_0^\infty
     (e^{-(a^2-1)t}-e^{-(b^2-1)t})\Theta_M(t)\,dt .
 \tag{55.5}
$$

积分合法性亦可由谱侧得到：该差指数因子在 $t>0$ 保持同号，故 Tonelli 可用于绝对值，且逐个积分后正是可和的预解差特征值。

使用 (54.8)，分别处理恒等元热项与几何轨迹项。恒等项有积分

$$
 \int_0^\infty(e^{-a^2t}-e^{-b^2t})t^{-3/2}dt
       =2\sqrt\pi(b-a),
$$

可把指数差表示为 $\int_a^b 2xt e^{-x^2t}dx$ 后交换积分，得到所示值。乘体积系数 $(4\pi)^{-3/2}|M|$，贡献 $|M|(b-a)/(4\pi)$。

## 55.4 Gaussian 变换给出对数导数

对于 $\ell>0$、$a>0$，有基本积分

$$
 \int_0^\infty t^{-1/2}e^{-a^2t-\ell^2/(4t)}dt
       =\frac{\sqrt\pi}{a}e^{-a\ell}.
 \tag{55.6}
$$

一种直接证明是把左端记成 $F(\ell)$；在 $\ell>0$ 对 $\ell$ 做两次微分，利用被积函数的 $t$ 导数分部积分，可得 $F''=a^2F$。两端边界项由指数衰减消失，并且 $F(\ell)\to0$ 当 $\ell\to\infty$；$F(0)=\Gamma(1/2)/a$ 由单调收敛得到。解此常系数方程即得 (55.6)。

将其代入几何热迹的每项并用 (55.4)，每个参数的几何积分均绝对收敛（因 $a,b>1$）。于是最终得到

$$
 \boxed{\operatorname{Tr}(A_s^{-1}-A_r^{-1})
 =\frac{|M|}{4\pi}(b-a)
       +\frac1{2a}\frac{Z_M'(s)}{Z_M(s)}
       -\frac1{2b}\frac{Z_M'(r)}{Z_M(r)}.}
 \tag{55.7}
$$

体积项反映局部高频谱，乘积对数导数反映闭测地线数据。由于两个预解算子各自的迹并不存在，(55.7) 不应被拆成两个普通预解算子迹的公式。下一章将采用 zeta 正规化解释单个移位算子的行列式，从而获得无需预解差的公式。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 取 $\ell=\log 2,\alpha=\pi/2$，求 (55.1) 两边及原始类的系数 $c_\gamma$。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 对一个原始类 $P$，把 (55.3) 限制到其所有幂并证明它正好等于 (55.2) 对应的双重乘积对数。

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 从 (55.3) 直接证明实数 $s>2$ 上 $\log Z_M(s)$ 单调严格递增且严格凹，并求 $\lim_{s\to\infty}Z_M(s)$。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 独立推导 (55.6) 中的常系数方程，具体写出对 $t$ 分部积分时的边界项为什么为零。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 取 $s=3,r=4$，写出 (55.7) 的体积与两个乘积对数导数系数，并用非负谱说明迹的符号。

</div>

[查看本章题解](SOLUTIONS.md#第五十五章)
