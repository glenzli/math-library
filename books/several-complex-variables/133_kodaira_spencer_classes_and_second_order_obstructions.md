# 第一百三十三章　Kodaira–Spencer 类与二阶延拓障碍

上一章将复结构的可积性写为 $\bar\partial\mu+B(\mu)=0$。若试图从给定复结构出发逐阶构造一个小变形，线性项给出可选的无穷小方向，二次项则可能阻止它继续延拓。这里严格区分坐标变化引起的平凡方向、上同调给出的无穷小方向与延拓到二阶的障碍，并构造一个确实存在非零二阶障碍的紧复流形。

## 133.1　线性化及无穷小坐标变化

使用前章符号，设形式参数 $t$ 对应小变形，在 $t=0$ 原复结构不变，并写
$$
                       \mu(t)=t\alpha+t^2\beta+O(t^3),
$$
其中 $\alpha,\beta$ 是 $T^{1,0}X$ 值 $(0,1)$ 形式。代入可积方程并比较次数：
$$
                        \bar\partial\alpha=0,\qquad
                        \bar\partial\beta=-B(\alpha).
\tag{133.1}
$$
第一式只是无穷小可积性；在这一阶，改变底层光滑坐标也会产生非零 $\alpha$。设 $F_t$ 是实光滑微分同胚形成的局部流，$F_0=\operatorname{id}$，生成实向量场 $W$，写 $W=\xi+\bar\xi$，其中 $\xi$ 为 $(1,0)$ 部分。对于原 $(0,1)$ 方向 $D_{\bar j}=\partial_{\bar z_j}$，其拉回向量场满足
$$
              F_t^*D_{\bar j}
                =D_{\bar j}+t[W,D_{\bar j}]+O(t^2).
$$
这个拉回公式由微分同胚的逆微分求导（Lie 导数）得到。计算括号的原 $(1,0)$ 分量为 $-\partial_{\bar z_j}\xi$；原 $(0,1)$ 分量改变了框架，但把投影重新归一化到原 $T^{0,1}$ 不会改变一阶图像系数。因此由拉回复结构产生的第一阶 Beltrami 张量为 $-\bar\partial\xi$。反向对任意光滑 $\xi$，取实向量场 $\xi+\bar\xi$ 的局部时间流即可实现这一阶变化；紧流形上可对全流形取足够小时间。

若原来已有一阶项 $\alpha$，同一拉回操作在一阶将它改为 $\alpha-\bar\partial\xi$，因为 $t\alpha$ 自身的 Pullback 变化是二阶的。因此模掉无穷小微分同胚的可积一阶方向，恰由
$$
               H^{0,1}_{\bar\partial}(X,T^{1,0}X)
                   =\frac{\ker(\bar\partial:\mathcal A^{0,1}(T^{1,0})\to
                                      \mathcal A^{0,2}(T^{1,0}))}
                          {\operatorname{im}(\bar\partial:\mathcal A^{0,0}(T^{1,0})\to
                                      \mathcal A^{0,1}(T^{1,0}))}
\tag{133.2}
$$
刻画。一族复结构的一阶导数所给的类称为 Kodaira–Spencer 类。这里的“方向”是无穷小（模 $t^2$）意义，不等于每个上同调类都可实现为真实全纯变形。

## 133.2　第二阶障碍是一个上同调类

假设 $\bar\partial\alpha=0$。在局部原全纯坐标中用 $\alpha_{\bar j}$ 表示其 $(1,0)$ 向量场系数，则闭合性为 $\partial_{\bar z_j}\alpha_{\bar k}=\partial_{\bar z_k}\alpha_{\bar j}$，而 $B(\alpha)_{\bar j\bar k}=[\alpha_{\bar j},\alpha_{\bar k}]$。因为反全纯微分与原坐标中的 $\partial_{z_a}$ 交换，它满足对括号的 Leibniz 法则。于是
$$
\begin{aligned}
 (\bar\partial B(\alpha))_{\bar i\bar j\bar k}
  &=\partial_{\bar z_i}[\alpha_{\bar j},\alpha_{\bar k}]
     +\partial_{\bar z_j}[\alpha_{\bar k},\alpha_{\bar i}]
     +\partial_{\bar z_k}[\alpha_{\bar i},\alpha_{\bar j}]\\
  &=0 .
\end{aligned}
$$
第二个等号由展开六项并使用 $\bar\partial\alpha=0$ 成对抵消，例如 $[\partial_{\bar z_i}\alpha_{\bar j},\alpha_{\bar k}]$ 与 $[\alpha_{\bar k},\partial_{\bar z_j}\alpha_{\bar i}]$ 恰相反。故 (133.1) 的第二式可解当且仅当
$$
                       [B(\alpha)]=0\quad
                   \text{于 }H^{0,2}_{\bar\partial}(X,T^{1,0}X).
\tag{133.3}
$$
而且这个类与选择的一阶代表无关。设 $\alpha'=\alpha+\bar\partial\xi$，记 $\gamma_{\bar k}=[\xi,\alpha_{\bar k}]+\tfrac12[\xi,\partial_{\bar z_k}\xi]$。同前章的括号型别论证，这定义全局 $T^{1,0}$ 值 $(0,1)$ 形式（反全纯形式的换图系数不被 $\partial_z$ 微分）。将 $\bar\partial\gamma$ 展开：
$$
\begin{aligned}
(\bar\partial\gamma)_{\bar j\bar k}
 &= [\partial_{\bar z_j}\xi,\alpha_{\bar k}]
       -[\partial_{\bar z_k}\xi,\alpha_{\bar j}]
       +[\partial_{\bar z_j}\xi,\partial_{\bar z_k}\xi]\\
 &=B(\alpha')_{\bar j\bar k}-B(\alpha)_{\bar j\bar k}.
\end{aligned}
$$
其中含 $[\xi,\partial_{\bar z_j}\alpha_{\bar k}-\partial_{\bar z_k}\alpha_{\bar j}]$ 和混合反全纯二阶导数差的项都为零，剩余两个半系数的对易项相加为一个完整括号。所以 (133.3) 只依赖 (133.2) 的一阶类。

这一论证准确地证明了延拓到模 $t^3$ 的障碍：若类为零，取任一 $\beta$ 满足第二式，即得到可积方程至二阶；若类非零，不存在这样的 $\beta$。即便所有二阶障碍消失，也不能据此断言所有高阶方程可解并收敛为真正变形；更多条件需要另行证明。

## 133.3　复环面的常系数方向全部可实现

对 $T=\mathbb C^g/\Lambda$，全纯切丛由常系数 $\partial_{z_a}$ 全局平凡化。因此 $T^{1,0}$ 值 Dolbeault 复形就是 $g$ 份普通 Dolbeault 复形的直和；由第 126.2 节，$H^{0,1}(T,T^{1,0}T)$ 由常系数 $\alpha=\sum_{j,a}M_{aj}d\bar z_j\otimes\partial_{z_a}$ 代表，维数为 $g^2$。$H^{0,2}$ 的维数为 $g\binom g2$，可能非零，却不表示实际存在二阶障碍，因为常系数向量场两两括号为零。于是任意一阶类都有 $B(\alpha)=0$ 的代表。

更强的是这些代表产生真正的小复结构变形：取 $\mu(t)=t\alpha$，对足够小的复 $t$，有 $\|tM\|<1$，可积方程恒成立，并由前章 $w=z-tM\bar z$ 显式得到新复环面。甚至在局部总空间取坐标 $(w,t)$，原格作用变为 $(w,t)\mapsto(w+\lambda-tM\bar\lambda,t)$，是全纯的；在足够小参数邻域，实线性变换的最小奇异值有统一正下界，故此参数族的格作用自由且适当不连续，定义一个全纯族。这证明每个无穷小方向都可实现，而不在这里声称该族已经满足所有关于完备模空间的更强泛性质。

## 133.4　一个非零二阶障碍的紧复例子

为看到二阶障碍可能真实存在，先在 $\mathbb C^3$ 赋群乘法
$$
         (x,y,z)(x',y',z')=(x+x',y+y',z+z'+xy').
$$
Gaussian 整数三元组构成离散子群 $\Gamma$，因为乘法和逆 $(x,y,z)^{-1}=(-x,-y,-z+xy)$ 保持 Gaussian 整数。令 $S=\Gamma\backslash\mathbb C^3$ 为左平移商。作用全纯、自由且适当不连续：固定紧集与其左平移相交时，格群元的前两个分量有界，继而第三个分量也由群乘法有界。商紧，因为可用 Gaussian 整数平移先把 $x,y$ 归入单位基本方形，再用中心格平移将 $z$ 也归入单位方形。故其光滑紧复流形结构明确。

左不变全纯向量场
$$
               X_1=\partial_x,\qquad X_2=\partial_y+x\partial_z,\qquad
               X_3=\partial_z
$$
下降到 $S$（直接代入左平移微分即可核对），且 $[X_1,X_2]=X_3$。取另一个复环面 $A=(\mathbb C/(\mathbb Z+i\mathbb Z))^2$，以 $w_1,w_2$ 表示覆盖坐标。在紧复流形 $X=S\times A$ 上，将这些向量场和形式从各自因子拉回，令
$$
                  \alpha=d\bar w_1\otimes X_1+d\bar w_2\otimes X_2 .
$$
系数向量场全纯，形式闭，故 $\bar\partial\alpha=0$。按括号定义，
$$
                         B(\alpha)=d\bar w_1\wedge d\bar w_2\otimes X_3 .
$$
证明它不是 $\bar\partial$ 正合：固定 $p\in S$，取切片 $A_p=\{p\}\times A$。在该全纯切片上，$T^{1,0}X$ 的限制有平凡因子 $T_p^{1,0}S$；若 $B(\alpha)=\bar\partial\beta$，限制并投影到此因子，再取一个在 $X_3(p)$ 上值为 $1$ 的线性泛函，将推出 $d\bar w_1\wedge d\bar w_2$ 在 $A$ 上 $\bar\partial$ 正合。然而该常系数形式非零，由第 126.2 节是非零的 Dolbeault 调和代表，不可能正合。这就得到非零障碍 (133.3)，所以此一阶方向不能延拓至二阶。此例不属于前节复环面情形，且论证没有要求 $S$ 是 Kähler 流形。

## 习题

<div data-mb-exercise="ch133-ex01">

**练习 133.1。** 在原全纯坐标中对实向量场 $W=\xi+\bar\xi$ 计算 $[W,\partial_{\bar z_j}]$ 的 $(1,0)$ 与 $(0,1)$ 分量，并由此验证拉回的图像系数的一阶变化。

</div>

<div data-mb-exercise="ch133-ex02">

**练习 133.2。** 若 $\alpha=\bar\partial\xi$，直接构造一个 $\beta$ 使 (133.1) 的第二式成立，不引用整个变形理论。

</div>

<div data-mb-exercise="ch133-ex03">

**练习 133.3。** 设 $T$ 为复维 $4$ 的复环面，分别计算 $H^{0,1}(T,T^{1,0}T)$ 与 $H^{0,2}(T,T^{1,0}T)$ 的维数，并说明非零的第二个空间为何不妨碍本章的全部常系数变形。

</div>

<div data-mb-exercise="ch133-ex04">

**练习 133.4。** 在第 133.4 节的复群 $S$ 上，显式求左平移的微分，验证 $X_1,X_2,X_3$ 确实下降至商，并计算三个基本向量场的所有两两括号。

</div>

<div data-mb-exercise="ch133-ex05">

**练习 133.5。** 在第 133.4 节的紧复流形上改取 $\alpha'=d\bar w_1\otimes X_1+d\bar w_2\otimes X_3$。证明其一阶闭合且二阶障碍为零，说明这与原例的差异来自何处。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十三章)
