# 第四章　最低次项何时决定局部重数

两条曲线在原点的最低次项分别是 $x^2$ 和 $y^3$。即使后面各添了许多高次项，原点仍恰好数六次。但如果两个最低次项有同一个因子，不能直接相乘了。本章要看清这两种情形的区别：前一种不会漏掉关系，后一种在有限阶截断中已经能看出多出来的重数。最后再说明，方程本身有好几个因子时，怎样把每个因子的贡献相加。

设 $k$ 是任意域，$R=k[x,y]_{(x,y)}$，$\mathfrak m=(x,y)R$。沿用第一章的局部商环计数；当商有限维时，写 $i_O(f,g)=\dim_k R/(f,g)$。本章允许 $f,g$ 是非零局部环元素；若其中之一为单位，则局部商为零，计数为零。

## 4.1 从局部环取最低次齐次部分

**定义 4.1（阶与初始式）。** 对非零 $f\in R$，其阶 $\nu(f)$ 是满足 $f\in\mathfrak m^d$ 的最大整数 $d$。约定 $\nu(0)=+\infty$。非零 $f$ 在 $\mathfrak m^d/\mathfrak m^{d+1}$ 中的像称为初始式，记作 $\operatorname{in}(f)$。在坐标中，它就是最低次的非零齐次部分。

这一说法对分式也成立。模 $\mathfrak m^{d+1}$ 时，若分母为 $s_0+s_+$，其中 $s_0\in k^\times$、$s_+\in(x,y)$，它的逆可用有限的几何和得到。因此每个截断 $R/\mathfrak m^{d+1}$ 都是多项式模 $(x,y)^{d+1}$；阶可以从分子的最低次项读出，初始式再除以分母的常数项。特别地
$$
\operatorname{gr}_{\mathfrak m}R
=\bigoplus_{d\ge0}\mathfrak m^d/\mathfrak m^{d+1}
\cong S:=k[X,Y],
$$
其中 $X,Y$ 对应 $x,y$ 的一次像。因为 $S$ 是整环，非零乘积的阶相加，初始式也相乘。非零多项式的初始式若分裂为线性因子，这些因子给出它在原点的切向；在代数闭域上，任意二元非零齐次多项式都能这样分裂。

**引理 4.2（商的分次关系）。** 设 $J\subset R$ 是理想，$\operatorname{in}(J)$ 表示由所有非零 $h\in J$ 的初始式生成的齐次理想。令 $A=R/J$、$\overline{\mathfrak m}=\mathfrak mA$，则
$$
\operatorname{gr}_{\overline{\mathfrak m}}A\cong S/\operatorname{in}(J).
$$

**证明。** 从 $R\to A$ 诱导的分次映射逐次满射，因为 $\overline{\mathfrak m}^d$ 正是 $\mathfrak m^d$ 的像。若 $u\in\mathfrak m^d$ 的次数 $d$ 的像落在核中，则 $u\in J+\mathfrak m^{d+1}$，可写 $u=h+w$，其中 $h\in J$、$w\in\mathfrak m^{d+1}$。若 $u$ 的次数 $d$ 的像非零，它便是 $h$ 的初始式。反过来，$J$ 的每个初始式都映到零，核也包含它们生成的理想。于是核就是 $\operatorname{in}(J)$。

这还没有证明 $\operatorname{in}((f,g))$ 仅由 $\operatorname{in}(f),\operatorname{in}(g)$ 生成，因为两项的最低次部分相互抵消，可能产生新的初始式。下一节正要排除这一困难。

## 4.2 两个互素齐次式怎样计数

**引理 4.3（齐次商的 Hilbert 级数）。** 设 $P=k[X_1,\ldots,X_r]$ 取普通总次数分次，非零的齐次式 $F,G$ 次数分别为 $a,b>0$，且 $\gcd(F,G)=1$。则
$$
\sum_{d\ge0}\dim_k(P/(F,G))_d\,t^d
=\frac{(1-t^a)(1-t^b)}{(1-t)^r}.
$$

**证明。** 记 $P(-a)_d=P_{d-a}$，负次数分量为零。有保持次数的序列
$$
0\to P(-a-b)\xrightarrow{w\mapsto(-Gw,Fw)}
P(-a)\oplus P(-b)\xrightarrow{(u,v)\mapsto Fu+Gv}
P\to P/(F,G)\to0.
$$
第一箭头为单射，因 $P$ 是整环、$F\ne0$。若 $Fu+Gv=0$，则 $F$ 整除 $Gv$，由唯一分解和互素性得 $F$ 整除 $v$。写 $v=Fw$ 并消去 $F$，得 $u=-Gw$。因此这里正合，末端正合由商的定义得到。每一齐次次数取维数的交错和，再用 $\sum_d\dim_k P_d\,t^d=(1-t)^{-r}$（每个变量贡献 $1+t+t^2+\cdots$），便给出公式。

**定理 4.4（互素的初始式）。** 设 $f,g\in\mathfrak m$ 非零，$a=\nu(f)$、$b=\nu(g)$，记 $F=\operatorname{in}(f)$、$G=\operatorname{in}(g)$。若 $F,G$ 互素，则
$$
\operatorname{gr}_{\overline{\mathfrak m}}(R/(f,g))\cong k[X,Y]/(F,G),
\qquad i_O(f,g)=ab.
$$

**证明。** 验证 $\operatorname{in}((f,g))=(F,G)$。任给非零 $h=uf+vg$，记 $s=\min\{\nu(u)+a,\nu(v)+b\}$。若 $s=\nu(h)$，$h$ 的初始式是两项在次数 $s$ 上的和，故属于 $(F,G)$。若 $s<\nu(h)$，两项在该最低阶必须同时非零并相消。令 $U,V$ 为 $u,v$ 的初始式，则有 $UF+VG=0$。由引理 4.3 证明中的互素性论证，可写 $U=HG$、$V=-HF$，其中 $H$ 齐次；这一齐次性来自 $V=-HF$，乘非零齐次 $F$ 不会让 $H$ 的不同次数混成一个次数。

把 $H$ 用相同系数的多项式 $\widetilde H(x,y)$ 提升到 $R$，将系数换成
$$
u'=u-\widetilde H g,\qquad v'=v+\widetilde H f.
$$
它们仍给出 $h=u'f+v'g$，但两项在次数 $s$ 的部分都消失，故新的最小阶至少增一。由于最小阶不能超过固定的 $\nu(h)$，过程有限步就得到第一种情形。因此所有 $h$ 的初始式都在 $(F,G)$，反向包含来自 $f,g\in J$。现在应用引理 4.2，得所述分次同构。

由引理 4.3，分次商在 $r=2$ 时的级数是
$$
(1+t+\cdots+t^{a-1})(1+t+\cdots+t^{b-1}).
$$
因此取 $N=a+b-1$，已经有 $\overline{\mathfrak m}^N=\overline{\mathfrak m}^{N+1}$。这个理想由次数 $N$ 的有限个单项式生成。在局部环 $A=R/(f,g)$ 中，由 Nakayama 引理，$\overline{\mathfrak m}^N=0$（也可像第三章那样，把这些生成元写成 $v=Mv$，以单位 $\det(I-M)$ 消去它们）。所以过滤确实终止，$A$ 的维数等于各分次维数之和，把级数的多项式在 $t=1$ 取值便得 $ab$。

当 $a=b=1$ 时，两初始式互素就是两条切线不同，结论回到第一章的横交计数。现在任一式可以有更高阶，仍不必先解出曲线分支。

## 4.3 共享切向会在哪里多出重数

**命题 4.5（截断给出的下界）。** 沿用定理 4.4 的记号，但不假定 $F,G$ 互素。设 $c=\deg\gcd(F,G)$。若 $i_O(f,g)$ 有限，则
$$
i_O(f,g)\ \ge\ ab+c .
$$
特别地，有限相交时，$i_O(f,g)=ab$ 当且仅当 $F,G$ 互素。

**证明。** 令 $d=a+b-1$、$T_s=R/\mathfrak m^{s+1}$（以下用到的 $s$ 非负）。考虑线性映射
$$
T_{b-1}\oplus T_{a-1}\longrightarrow T_d,\qquad
(u,v)\longmapsto fu+gv .
$$
由 $\nu(f)=a,\ \nu(g)=b$，改变代表只改变次数至少为 $d+1$ 的项，故映射良定。它的像是 $(f,g)$ 在截断环的像，余核是 $A/\overline{\mathfrak m}^{d+1}$，其中 $A=R/(f,g)$。由 $\dim_k T_s=\binom{s+2}{2}$，目标维数减源维数为
$$
\binom{a+b+1}{2}-\binom{b+1}{2}-\binom{a+1}{2}=ab .
$$
若 $c=0$，已有所需下界。若 $c>0$，取齐次的最大公因式 $L$ 并写 $F=LF',\,G=LG'$。这里可以取齐次因子，因为在多项式整环中乘积的最高与最低次数分别相加；若乘积齐次，各因子的这两个次数也须相等。对任意次数 $c-1$ 的齐次式 $H$，把 $(HG',-HF')$ 看作两份截断环中的元素。两个分量的次数分别为 $b-1,a-1$，而经映射相乘后在次数 $d$ 的项是 $FHG'-GHF'=0$，更低项也没有，故落在核中。由 $S$ 为整环，$H\mapsto(HG',-HF')$ 单射，给出维数 $c$ 的子空间。于是
$$
\dim_k A\ \ge\ \dim_k(A/\overline{\mathfrak m}^{d+1})
=\dim T_d-\dim(T_{b-1}\oplus T_{a-1})+\dim\ker
\ \ge\ ab+c .
$$
结合定理 4.4 即得最后的等号判据。

这个下界只用一次截断。它不保证 $ab+c$ 就是全数：当两个方程直到很高次才彼此分开时，还会有较深层的贡献。

## 4.4 方程分成几个因子，重数怎样相加

**命题 4.6（局部乘积的可加性）。** 对非零 $f,g,h\in R$，若 $i_O(f,g)$、$i_O(f,h)$ 都有限，则 $i_O(f,gh)$ 有限且
$$
i_O(f,gh)=i_O(f,g)+i_O(f,h).
$$
反过来，$i_O(f,gh)$ 有限必使右边两项有限。

**证明。** 若 $R/(f,h)$ 有限维，其极大理想的幂最终稳定，由 Nakayama 引理最终为零；若商为零同样成立。故存在 $N$ 使 $x^N,y^N\in(f,h)R$。任何 $f,h$ 的公共因子都会同时整除 $x^N,y^N$。$R$ 是多项式唯一分解整环的局部化，$x,y$ 在 $R$ 中仍是不相伴的素元，故 $f,h$ 没有公共的非单位因子。于是若 $h u\in(f)$，唯一分解说明 $u\in(f)$。

考虑
$$
0\to R/(f,g)\xrightarrow{[u]\mapsto[hu]}R/(f,gh)
\longrightarrow R/(f,h)\to0 .
$$
第一个箭头良定，因为乘 $h$ 将 $g$ 变为 $gh$。若 $hu=af+bgh$，则 $h(u-bg)\in(f)$，由上一段可消去 $h$，得到 $u\in(f,g)$，故该箭头单射。最后一箭头是商映射；其核是模 $(f,gh)$ 后由 $h$ 生成的理想，正是乘 $h$ 的箭头的像。由两边有限维，取维数即得结论。反向由 $(f,gh)\subset(f,g)$ 且 $(f,gh)\subset(f,h)$，从有限维空间取商即可。

**例题 4.7（同样二阶，仍能数到五次）。** 取 $f=y(y-x)$、$g=y^2-x^3$。由于初始式 $Y(Y-X)$ 和 $Y^2$ 的最大公因式为 $Y$，有限时由命题 4.5 至少数五次。沿 $y=0$ 代入 $g$ 得 $-x^3$，沿 $y=x$ 代入得 $x^2(1-x)$。因 $1-x$ 在原点可逆，两支分别给出 $3,2$；应用命题 4.6，并用 $(f,g)=(g,f)$ 交换角色，可知总数恰为 $5$。

下一章用同一个分次计数引理处理齐次的射影平面方程。进一步的局部性质可参看 [Fulton《Algebraic Curves》§3.3](https://www.math.lsa.umich.edu/~wfulton/CurveBook.pdf#page=45)。

## 习题

[查看本章题解](SOLUTIONS.md#第四章)

<div data-mb-exercise="ch04-ex01">

**练习 4.1。** 令 $f=x^2+xy^2$、$g=y^3+x^3y$。求原点的局部重数，并证明 $1,y,y^2,x,xy,xy^2$ 在交叉商环中的类是一个 $k$-基。提示：先在分次商中找基，再比较每个关系的最低次。

</div>

<div data-mb-exercise="ch04-ex02">

**练习 4.2。** 令 $f=(y-x^2)^2(y+x)$、$g=y-x^3$。分别用局部乘积的可加性和消去 $y$ 计算 $i_O(f,g)$。

</div>

<div data-mb-exercise="ch04-ex03">

**练习 4.3。** 令 $f=y^2-x^3$、$g=y^2-x^5$。求 $i_O(f,g)$，并比较它与 $ab$、$ab+c$（$a,b,c$ 如命题 4.5）。

</div>

<div data-mb-exercise="ch04-ex04">

**练习 4.4。** 若 $f,g$ 在原点交叉商有限维，证明对任意正整数 $r,s$，
$$
i_O(f^r,g^s)=rs\,i_O(f,g).
$$
并计算 $i_O((y-x^2)^2,(y+x)^3)$。

</div>

<div data-mb-exercise="ch04-ex05">

**练习 4.5。** 令 $f=x(x-y)$、$g=x(x+y)$。说明不论域的特征为何，$(f,g)$ 的局部商都无限维。去掉 $g$ 的因子 $x$ 后，分别在特征不为 $2$ 和特征为 $2$ 时判断局部商是否有限，并在有限时求重数。

</div>
