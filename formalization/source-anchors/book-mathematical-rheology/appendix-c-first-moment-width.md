# #h-dedf68a07242916e 已知质量和均值时的 Stieltjes 宽度

习题 #h-a5f72f9eafebb4e0（已知均值的 Stieltjes 宽度）。 假设仅知总质量为一和平均速率 $c\in(a,b)$，利用第38.1题的节点，求 $U(s)-L(s)$ 的精确分式。核对 (39.3) 的分子。

解答 #h-b4cfb4f96a16c807（对应 @h-a5f72f9eafebb4e0）。由第38.1题，下端 $L=1/(s+c)$、上端
$$
 U=\frac{(b-c)(s+b)+(c-a)(s+a)}
         {(b-a)(s+a)(s+b)}=\frac{s+a+b-c}{(s+a)(s+b)}.
$$
于是
$$
 U-L=\frac{(s+a+b-c)(s+c)-(s+a)(s+b)}
          {(s+a)(s+b)(s+c)}
     =\frac{(c-a)(b-c)}{(s+a)(s+b)(s+c)}.
$$
由 (39.3) 的分子也可直接算
$\int(r-c)^2d\mu+\int(r-a)(b-r)d\mu
=m_2-c^2-m_2+(a+b)c-ab=(c-a)(b-c)$，未知二阶矩完全相消。
