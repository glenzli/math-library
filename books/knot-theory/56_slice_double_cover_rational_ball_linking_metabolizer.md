# 第五十六章　如果纽结能在四维球中张成圆盘，为什么它的二层覆盖必须有一个自正交的挠子群

上一章说明三维挠链接型是完美配对，并能由四维填充计算。本章反过来问：如果一个三维空间是某种同调很简单的四维填充的边界，它的链接型必须满足什么条件？对于纽结的切片圆盘，其二层分支覆盖恰给出有理同调球填充，所以有限群上出现一个可以直接检验的必要条件。它比只要求行列式是平方数更具体。

## 56.1 切片圆盘的二层覆盖

称光滑纽结 $K\subset S^3$ 为光滑切片纽结，若存在光滑正常嵌入圆盘 $D\subset B^4$，满足 $\partial D=K$。这里正常嵌入指圆盘内部在球内部，边界在球面，且具有标准边界领圈行为。取沿 $D$ 分支的双层覆盖 $W\to B^4$。其构造可先在圆盘外部用子午线模二覆盖，再按局部模型 $(x,z)\mapsto(x,z^2)$ 填充圆盘法向圆盘；边界自然是纽结二层分支覆盖 $Y=\Sigma_2(K)$。该空间为紧连通定向光滑四维流形。

它的模二同调可以直接用链复形检查。采用分支覆盖兼容的有限胞腔分解：先令圆盘为底胞腔子复形并细分，在分支处用局部双层模型提升。圆盘外的每个开胞腔有两个提升，圆盘上的胞腔只有一个。用 $\mathbb F_2$ 系数，从相对链 $C_*(B^4,D;\mathbb F_2)$ 到覆盖链的传递映射，将每个不在圆盘上的胞腔送到两个提升之和；落在圆盘的边界项在模二中抵消。因此它是链映射。覆盖投影则将每个提升送到底胞腔。逐胞腔检查可得短正合列

$$
 0\to C_*(B^4,D;\mathbb F_2)\xrightarrow{\mathrm{tr}}
 C_*(W;\mathbb F_2)\xrightarrow{\pi_*}
 C_*(B^4;\mathbb F_2)\to0.
 \tag{56.1}
$$

对于分支外胞腔，底有一维链、覆盖有两维链，投影核由两个提升之和生成；对圆盘内胞腔，投影为同构，相对链中没有该胞腔。该核检查使用特征二；在有理系数上不能照搬相同短正合列。

因为 $B^4,D$ 均可缩且相连，$H_*(B^4,D;\mathbb F_2)=0$。由 (56.1) 的长正合列，

$$
 H_*(W;\mathbb F_2)\simeq H_*(B^4;\mathbb F_2).
$$

整数同调有限生成，由 universal coefficient 定理，所有正维整数同调自由秩均为零（模二同调为零意味着自由部分为零），故 $W$ 也为有理同调球：$H_i(W;\mathbb Q)=0$ 对 $i>0$ 成立。这里不要求整数同调群全为零。再由 Poincaré–Lefschetz 对偶与有理长正合列，$Y$ 是有理同调三维球面。

## 56.2 有理同调球边界的子群阶数

现令 $W$ 为任意紧连通定向四维有理同调球，边界 $Y$ 闭且连通。写

$$
 G=H_1(Y;\mathbb Z),\qquad
 M=\ker(i_*:H_1(Y;\mathbb Z)\to H_1(W;\mathbb Z)),
 \quad i:Y\hookrightarrow W.
$$

$G$ 及 $W$ 的正维整数同调群均有限。由 PL 对偶与 universal coefficient 定理：

$$
 \begin{aligned}
 H_2(W,Y;\mathbb Z)&\simeq H^2(W;\mathbb Z),&
 |H^2(W;\mathbb Z)|&=|H_1(W;\mathbb Z)|,\\
 H_1(W,Y;\mathbb Z)&\simeq H^3(W;\mathbb Z),&
 |H^3(W;\mathbb Z)|&=|H_2(W;\mathbb Z)|.
 \end{aligned}
$$

因为这些上同调的 Hom 项来自有限同调群到 $\mathbb Z$ 的同态，全部为零；Ext 项则对任一有限群 $A$ 与 $A$ 同阶。

由于 $H_2(Y;\mathbb Z)=0$，且 $H_0(Y)\to H_0(W)$ 为同构，有整数长正合段

$$
 0\to H_2(W)\to H_2(W,Y)\to G
      \to H_1(W)\to H_1(W,Y)\to0 .
 \tag{56.2}
$$

令 $a=|H_1(W)|,b=|H_2(W)|$。边界同态的像 $M$ 因前两个群的阶而满足 $|M|=a/b$。同样由末两个群计算 $i_*$ 的像为 $a/b$。于是

$$
 \boxed{|G|=|M|^2.}
 \tag{56.3}
$$

特别地，若 $K$ 为切片纽结，由第一节的填充及第十六章二层覆盖同调与 Alexander 行列式的关系，

$$
 |\Delta_K(-1)|=|H_1(\Sigma_2(K);\mathbb Z)|
$$

必为平方数。这个必要条件不需要知道 $W$ 的整数同调具体是什么。

## 56.3 链接型在 M 上为什么完全为零

对于上一节的 $W,Y$，由 (56.2)，$M$ 为相对二同调向边界一同调映射的像。Poincaré–Lefschetz 对偶与限制映射的自然性给

$$
 \operatorname{PD}_Y(M)=i^*(H^2(W;\mathbb Z)) .
 \tag{56.4}
$$

该自然性可由 cap 乘积的边界公式直接理解：一个相对二循环的对偶是 $W$ 上的二上同调类，取其边界一循环等价于把对偶类限制在 $Y$ 上（整体符号不影响像）。

设 $m,n\in M$，由 (56.4) 分别选择 $u,v\in H^2(W;\mathbb Z)$ 使 $\operatorname{PD}_Y(m)=i^*u$、$\operatorname{PD}_Y(n)=i^*v$。因 $W$ 是有理同调球，由 Bockstein 长正合列，

$$
 \beta_W:H^1(W;\mathbb Q/\mathbb Z)\to H^2(W;\mathbb Z)
$$

为同构。令 $\theta=\beta_W^{-1}u$。由 Bockstein 的自然性，$\beta_Y i^*\theta=i^*u$，上一章 (55.2) 给

$$
 \lambda_Y(m,n)=\langle i^*\theta\smile i^*v,[Y]\rangle
 =\langle \theta\smile v,i_*[Y]\rangle=0.
 \tag{56.5}
$$

最后一步因为 $[Y]=\partial[W,Y]$（定向边界基本类），所以 $i_*[Y]=0$。这同时解释了为何只要求子群阶数不是完整的必要条件，而需要检查配对本身。

对任意子群 $M\subset G$，记 $M^\perp=\{x\in G:\lambda_Y(x,m)=0\ \forall m\in M\}$。完美配对给 $|M^\perp|=|G|/|M|$：限制映射 $\operatorname{Hom}(G,\mathbb Q/\mathbb Z)\to\operatorname{Hom}(M,\mathbb Q/\mathbb Z)$ 满射（$\mathbb Q/\mathbb Z$ 为可除群，对有限交换群可逐个加入生成元并解相应的整数倍方程），核对应 $M^\perp$。结合 (56.3)、(56.5)，$M\subset M^\perp$ 且两者同阶，因此

$$
 \boxed{M=M^\perp.}
 \tag{56.6}
$$

这样的子群称为链接型的代谢子群或 metabolizer。特别地切片纽结的二层分支覆盖挠链接型必存在 metabolizer。本章链论证同样适用于给出上述相应同调球填充的情形，但没有证明它充分推出切片。

## 56.4 平方群阶不等于存在 metabolizer

考虑 $G=(\mathbb Z/3)^2$，配对

$$
 \lambda((a,b),(c,d))=(ac+bd)/3\pmod{\mathbb Z}.
 \tag{56.7}
$$

它完美，群阶为九确是平方。但任何非零 $(a,b)$ 至少一个坐标为模三的单位，而模三单位平方只有一。故 $a^2+b^2$ 只能为一或二（非零情形），从不被三整除。没有非零自配对为零的元素，更不存在阶为三的代谢子群。

这个形式可实现为两个 $L(3,1)$ 的同向连通和（乘整体负号不改变自配对是否为零），由第五十四章的有理纽结构造，可取两个同向 $K(3,1)$ 纽结的连通和。纽结连通和的双层分支覆盖是两覆盖的连通和：分解球面与纽结交于两点，这个二点分支的双层球面覆盖仍为球面；将两侧沿球面切开并拼合，就给相应覆盖的连通和。链接型在两侧正交直和，因为可选择每侧内的循环和二链（挖掉三球不改变一阶同调，挠循环的倍数仍可在各侧取二链）。所以该纽结行列式为九却非切片。

相反，若考虑 $G=\mathbb Z/p^2$（$p>0$），配对 $k ab/p^2\bmod\mathbb Z$，其中 $\gcd(k,p)=1$，则唯一阶为 $p$ 的子群由 $p$ 生成，它的任意元素之间的配对都是整数，故为 metabolizer；这说明对某些群，链接型条件并不比平方阶条件强。各种其他切片障碍仍可能发挥作用。

## 习题

<div data-mb-exercise="ch56-ex01">

**练习 56.1。** 在 (56.1) 中分别对一个分支内、一个分支外胞腔验证链群正合性，解释模二系数的必要性。

</div>

<div data-mb-exercise="ch56-ex02">

**练习 56.2。** 设某有理同调球填充具 $|H_1(W)|=12,|H_2(W)|=2$，求边界群阶与其 metabolizer 的阶。

</div>

<div data-mb-exercise="ch56-ex03">

**练习 56.3。** 对 $G=(\mathbb Z/5)^2$ 上的配对 $(ac+bd)/5\bmod\mathbb Z$，找一个 metabolizer 并验证。与 (56.7) 比较说明素数不同为什么结论可不同。

</div>

<div data-mb-exercise="ch56-ex04">

**练习 56.4。** 若 $Y$ 的链接型为两个模七循环群上的正负配对直和，即 $(ac-bd)/7\bmod\mathbb Z$，求一个 metabolizer 并说明仅靠本章障碍不能排除它为有理同调球边界。

</div>

<div data-mb-exercise="ch56-ex05">

**练习 56.5。** 对 $G=\mathbb Z/36$ 上的完美链接型 $\lambda(a,b)=5ab/36\bmod\mathbb Z$，求唯一阶为六的子群，验证它是否满足 (56.6)。

</div>

[查看本章题解](SOLUTIONS.md#第五十六章)
