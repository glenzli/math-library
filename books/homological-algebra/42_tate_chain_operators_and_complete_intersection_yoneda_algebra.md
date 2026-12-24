# 第四十二章　Tate 分解上的收缩算子怎样给出完全交环的 Yoneda 代数

上一章已经证明了完全交的最小自由分解具有外代数乘除幂塔的基，并由此读出 Betti 级数。但是基的数目看不出扩张类的拼接方式：例如一次类的平方可能为零，也可能等于某个二次类。下面回到分解本身，把方程拆成坐标的一次组合和二次组合，用两个简单的链算子给所有一次类和二次类找到提升。这将给出自扩张代数的完整乘法，不是只给出它的向量空间维数。

## 42.1　把分解写成楔乘、收缩和降除幂

保持第四十一章的假设：$(Q,\mathfrak n,k)$ 是交换 Noether 局部环，$\mathfrak n$ 由正则列 $x_1,\ldots,x_e$ 生成，$f_1,\ldots,f_c\in\mathfrak n^2$ 是正则列，$R=Q/(f_1,\ldots,f_c)$。选
$$
 f_j=\sum_i a_{ji}x_i,\qquad
 a_{ji}=\sum_h b_{jih}x_h,\qquad a_{ji}\in\mathfrak n ,
 \tag{42.1}
$$
其中所有系数在 $Q$ 中选取。用上横线表示在 $R$ 中的像，用上帽表示进一步投到剩余域 $k$ 的像。本章的三个独立指标分别是方程号 $j$ 及两个坐标号 $i,h$。

第四十一章的最小 Tate 分解记为 $P_\bullet$，其齐次基为外单项式 $\xi_{i_1}\cdots\xi_{i_s}$ 乘除幂单项式 $\prod_j\gamma_j^{[m_j]}$，总次数是 $s+2\sum_j m_j$。令 $E_i$ 为左楔乘 $\xi_i$，$C_i$ 为外代数上对 $\xi_i$ 的收缩（删除该因子，乘其前面因子数的奇偶符号；若无该因子则取零）。令 $U_j$ 为把第 $j$ 组除幂指数恰降一的算子（若该指数为零则取零）。它们分别改变总次数 $+1,-1,-2$。外代数的定义直接给出
$$
 C_iC_h+C_hC_i=0,\quad E_iE_h+E_hE_i=0,\quad
 C_iE_h+E_hC_i=\delta_{ih}I,\quad C_i^2=E_i^2=0.
 \tag{42.2}
$$
例如最后的混合公式可由收缩对楔积的带符号导数规则核对：$C_i(\xi_h u)=\delta_{ih}u-\xi_h C_i(u)$。这些关系在特征二仍有效，平方为零来自外代数定义。$U_j$ 两两交换，并且与全部 $E_i,C_i$ 交换，因为它只改除幂指数。于是 (41.1) 的微分可写为
$$
 D=\sum_i\bar x_i C_i+\sum_{j,i}\bar a_{ji}E_iU_j.
 \tag{42.3}
$$
这里使用 $(-1)^{|u|}uz_j=z_ju$ 将第二部分变为左楔乘；没有改变第四十一章的微分。

## 42.2　一次类的提升必须加一个校正项

二次算子 $U_j$ 与 $D$ 交换，因此可直接作为二次 Ext 类的降次数提升。纯收缩 $C_i$ 一般不能用于一次类，因为由 (42.2) 有
$$
 DC_i+C_iD=\sum_j\bar a_{ji}U_j .
$$
然而 $DE_h+E_hD=\bar x_hI$，而 (42.1) 就把 $\bar a_{ji}$ 写成 $\bar x_h$ 的组合。所以定义
$$
 A_i=C_i-\sum_{j,h}\bar b_{jih}E_hU_j .
 \tag{42.4}
$$

**引理 42.1（校正后的链算子）。** $DA_i+A_iD=0$，并且
$$
 \begin{aligned}
 A_iA_h+A_hA_i&=-\sum_j(\bar b_{jih}+\bar b_{jhi})U_j,\\
 A_i^2&=-\sum_j\bar b_{jii}U_j.
 \end{aligned}
 \tag{42.5}
$$

**证明。** (42.3) 和 (42.2) 给出上面两条与 $D$ 的反交换式，代入 (42.4)，得 $\sum_j(\bar a_{ji}-\sum_h\bar b_{jih}\bar x_h)U_j=0$。令 $B_i=\sum_{j,h}\bar b_{jih}E_hU_j$，由于 $U_j$ 互相交换，$B_iB_h+B_hB_i=0$（每个 $E$ 的混合反交换式为零），而 $B_i^2=0$ 还可直接把不同楔乘项成对合并，同一楔乘项平方本身为零。故
$$
 (C_i-B_i)(C_h-B_h)+(C_h-B_h)(C_i-B_i)
 =-\{C_i,B_h\}-\{C_h,B_i\},
$$
其中 $\{L,M\}=LM+ML$。按 (42.2) 展开即是第一式。直接平方 $(C_i-B_i)^2$ 得第二式，未除以二，故包含特征二。$\square$

令增广 $\pi:P_0\to k$，定义 $\alpha_i\in\operatorname{Ext}^1_R(k,k)$ 为 $\pi A_i$ 的类，$\theta_j\in\operatorname{Ext}^2_R(k,k)$ 为 $\pi U_j$ 的类，均只在相应来源次数读取。最小分解的 $\operatorname{Hom}_R(P_\bullet,k)$ 微分为零，故 $\alpha_i$ 是 $\xi_i$ 的对偶。$\theta_j$ 在 $\gamma_j$ 上取一，在其他二次基上取零。按照第二十一章引理 21.1 的无移位符号比较图，一次类的提升必须取
$$
 L_n^{(i)}=(-1)^n A_i:P_{n+1}\to P_n ;
 \tag{42.6}
$$
由于 $D A_i=-A_iD$，它满足 $DL_n^{(i)}=L_{n-1}^{(i)}D$。二次类的提升直接用 $U_j:P_{n+2}\to P_n$，不需要奇偶符号。于是同一次类拼接自己的代表为 $-\pi A_i^2$，同样两个一次类乘积相加读出 $-\pi(A_iA_h+A_hA_i)$。这个额外负号恰抵消了 (42.5) 中的负号。

## 42.3　完整乘法呈示及基

**定理 42.2（完全交的剩余域 Yoneda 代数）。** 令 $\mathcal E=\operatorname{Ext}^\ast_R(k,k)$，其零次为 $k$。它是由 $\alpha_1,\ldots,\alpha_e$（度一）与 $\theta_1,\ldots,\theta_c$（度二）生成的分次 $k$-代数。关系恰由下列式生成：
$$
 \begin{aligned}
 \theta_j\theta_\ell&=\theta_\ell\theta_j,\qquad
 \theta_j\alpha_i=\alpha_i\theta_j,\\
 \alpha_i^2&=\sum_j\widehat b_{jii}\theta_j,\\
 \alpha_i\alpha_h+\alpha_h\alpha_i
 &=\sum_j(\widehat b_{jih}+\widehat b_{jhi})\theta_j\quad(i<h).
 \end{aligned}
 \tag{42.7}
$$
它具有 $k$-基
$$
 \alpha_{i_1}\cdots\alpha_{i_s}
             \prod_{j=1}^c\theta_j^{m_j},
 \qquad i_1<\cdots<i_s,\quad m_j\ge0 .
 \tag{42.8}
$$

**证明。** 由第二十一章的提升复合公式以及 (42.5)、(42.6)，一次类的关系如 (42.7)。$U_j$ 与所有 $A_i,U_\ell$ 交换，且跨过二次移位不改变 (42.6) 的符号，故得到二次类之间及与一次类之间的交换关系。移位数为零时，$k$ 上标量在比较图中可由 $R$ 的任意对应元素的乘法提升，因 $R$ 交换，它与各类交换。这使关系确实定义 $k$-代数同态到 $\mathcal E$。

在形式代数中，用这些关系把所有 $\theta$ 移到右边；把相邻逆序 $\alpha$ 交换，误差项减少两枚 $\alpha$，再用平方关系去掉重复因子。按 $\alpha$ 的个数、逆序数的词典序归纳，该过程把任意词写作 (42.8) 的线性组合。

要证明这些词映到 $\mathcal E$ 后没有额外关系，在固定总次数 $n$ 比较它们对 Tate 基的取值。一个词若含 $s$ 次一次生成元，其提升的每个 $A_i$ 要么收缩，减少一枚外因子；要么用校正项增加一枚外因子并降一个除幂指数。若选择了 $k'$ 个校正项，则外次数 $l$ 最终变为 $l-s+2k'$；要到 $P_0$ 后取增广非零，必须有 $l=s-2k'\le s$。所以词在外次数大于 $s$ 的基上取零。当 $l=s$，只能选所有纯收缩，此时词在相应有序外单项式和相应除幂指数的基上取 $\pm1$，在同外次数的其他基上取零。符号来自有序收缩和比较图，与选取的 $R$-系数无关。因而按外次数排列的取值矩阵为三角形，同阶块是可逆的带符号对角矩阵。

每个总次数上的 (42.8) 个数恰等于第四十一章的 Betti 数，取值矩阵又可逆，故这些像确为整个 $\mathcal E^n$ 的基。由此得到满射、线性独立以及无其他关系三个断言。$\square$

从该呈示直接看出由二次生成元形成的自由多项式子代数 $k[\theta_1,\ldots,\theta_c]$ 位于中心，整个 $\mathcal E$ 是其上的秩 $2^e$ 自由模。对应的完全交同伦 Lie 代数背景见 [Avramov, Infinite Free Resolutions，§10.2](https://people.math.sc.edu/kustin/teaching/746/Avramov-Infinite-Free-Resolutions.pdf#page=100)。这里的乘法关系来自显式链提升，而非把 Tate 分解中的除幂代数直接取对偶——后者不提供所需拼接。

例如 $k[[x,y]]/(xy)$ 中选择 $a_{1x}=y,a_{1y}=0$。则 $\alpha_x^2=\alpha_y^2=0$，但 $\alpha_x\alpha_y+\alpha_y\alpha_x=\theta_1$。若把方程换为 $x^3+y^3$，则全部 $\widehat b$ 为零，两个一次类满足外代数关系，$\theta_1$ 仍为独立多项式生成元。两例的 Betti 级数相同，乘法却不同。

## 习题

<div data-mb-exercise="ch42-ex01">

**练习 42.1。** 对 $R=k[[x,y]]/(xy)$ 写出 $A_x,A_y$，直接计算它们的平方及反交换式，并由比较图符号求出 $\alpha_x\alpha_y+\alpha_y\alpha_x$。

</div>

<div data-mb-exercise="ch42-ex02">

**练习 42.2。** 对 $R=k[[x,y]]/(x^2+y^3)$ 写出完整的三生成元呈示，求每个次数的维数和一个三次基。

</div>

<div data-mb-exercise="ch42-ex03">

**练习 42.3。** 在特征二的域上取 $R=k[[x,y]]/(x^2+xy+y^2)$。求 $\alpha_x^2,\alpha_y^2,\alpha_x\alpha_y+\alpha_y\alpha_x$ 与 $(\alpha_x+\alpha_y)^2$。为什么不能只从反交换式中取 $h=i$ 再除以二？

</div>

<div data-mb-exercise="ch42-ex04">

**练习 42.4。** 对 $R=k[[x,y]]/(x^2,y^3)$，说明两方程形成正则列，写出度四 Ext 的基并验证 $\alpha_x^4$ 非零。

</div>

<div data-mb-exercise="ch42-ex05">

**练习 42.5。** 对 $f=xy$，也可取 $a_{1x}=0,a_{1y}=x$。重新计算校正算子并核对是否改变关系 (42.7)。说明这两个拆分为什么仍得到同一个拼接代数。

</div>
