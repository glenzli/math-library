# 解析组合学 · 第三十章

## 公式30.3（常权Motzkin计数） #h-b5b3eb6072dda222

原公式及组合证明31–37、定义首返7–27。实际Motzkin字删除水平步，按实际原位置记录布尔mask，true精确对应非水平步。合法步字投影到Mathlib真正DyckWord：任意起始高度k的合法终点/前缀计数严格等价于实际递归步法；k=0恰DyckWord的上下数量相等及所有前缀非负。确定性从给定mask按原顺序消费真实Dyck步，把其余位置填水平；在true数等于Dyck步长时严格恢复两分量，与原实际字两逆。实际长度n、k位true的布尔列表有限集合按首位false/true分割，图片不交且首位添加单射，由Pascal递推证明恰binom(n,k)。真正长度n的Motzkin游程与 Σ j≤⌊n/2⌋ ·实际2j真位mask × 实际半长j的DyckWord 双射，配对的常权积严格是 a^(n−2j)b^j。复用Mathlib精确DyckWord.card_dyckWord_semilength_eq_catalan 与 catalan_eq_centralBinom_div，其商是整数而非取整近似；实际有限和变换得(30.3)，任意交换半环包含任意零权。各高度常权系数相同，逐系数真形式幂级数相同，由已验首返式得 F=1+aXF+bX²F²。未认领普通Motzkin渐近、后续配题或Hankel。
